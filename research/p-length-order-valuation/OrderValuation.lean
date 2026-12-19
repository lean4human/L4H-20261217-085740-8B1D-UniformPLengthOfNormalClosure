import Target
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators

namespace KourovkaPLength

/-- The product of successive relative indices telescopes. -/
theorem prod_relIndex_eq {G : Type} [Group G] (N : ℕ → Subgroup G) (n : ℕ)
    (descending : ∀ i < n, N (i + 1) ≤ N i) :
    ∏ i ∈ Finset.range n, (N (i + 1)).relIndex (N i) = (N n).relIndex (N 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun i hi => descending i (Nat.lt_succ_of_lt hi)), mul_comm]
    have below (k : ℕ) (hk : k ≤ n) : N k ≤ N 0 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        exact (descending k (by omega)).trans (ih (by omega))
    exact Subgroup.relIndex_mul_relIndex _ _ _ (descending n (Nat.lt_succ_self n))
      (below n le_rfl)

/-- Each counted index contributes at least one power of the prime to the group order. -/
theorem pow_count_dvd_card {G : Type} [Group G] (p n : ℕ) (N : ℕ → Subgroup G)
    (first : N 0 = ⊤) (last : N n = ⊥) (descending : ∀ i < n, N (i + 1) ≤ N i) :
    p ^ ((Finset.range n).filter fun i => p ∣ (N (i + 1)).relIndex (N i)).card ∣
      Nat.card G := by
  classical
  let I := (Finset.range n).filter (fun i => p ∣ (N (i + 1)).relIndex (N i))
  change p ^ I.card ∣ Nat.card G
  have divisibility : (∏ _i ∈ I, p) ∣ (∏ i ∈ I, (N (i + 1)).relIndex (N i)) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun i h => (Finset.mem_filter.mp h).2)
  rw [Finset.prod_const] at divisibility
  have subset : I ⊆ Finset.range n := Finset.filter_subset _ _
  have step : (∏ i ∈ I, (N (i + 1)).relIndex (N i)) ∣
      (∏ i ∈ Finset.range n, (N (i + 1)).relIndex (N i)) :=
    Finset.prod_dvd_prod_of_subset I (Finset.range n) _ subset
  have product : ∏ i ∈ Finset.range n, (N (i + 1)).relIndex (N i) = Nat.card G := by
    rw [prod_relIndex_eq N n descending, first, last, Subgroup.relIndex_bot_left, Subgroup.card_top]
  exact product ▸ divisibility.trans step

theorem pLengthAtMost_order_valuation {G : Type} [Group G] [Finite G]
    {p b : ℕ} (prime : p.Prime) (bound : pLengthAtMost p b G) :
    pLengthAtMost p ((Nat.card G).factorization p) G := by
  obtain ⟨n, N, first, last, steps, _⟩ := bound
  refine ⟨n, N, first, last, steps, ?_⟩
  apply (prime.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
  exact pow_count_dvd_card p n N first last (fun i hi => (steps i hi).1.le)

/-- A finite p-soluble group has p-length at most the exponent in the order of a Sylow subgroup. -/
theorem pLengthAtMost_of_sylow_card {G : Type} [Group G] [Finite G]
    {p r : ℕ} [Fact p.Prime] (P : Sylow p G) (cardP : Nat.card P = p ^ r)
    (soluble : ∃ b, pLengthAtMost p b G) : pLengthAtMost p r G := by
  have prime := (inferInstance : Fact p.Prime).out
  have eq : Nat.factorization (Nat.card G) p = r := by
    have powers := P.card_eq_multiplicity.symm.trans cardP
    simpa only [Nat.factorization_pow_self prime] using
      congrArg (fun m : ℕ => m.factorization p) powers
  obtain ⟨_, bound⟩ := soluble
  rw [← eq]
  exact pLengthAtMost_order_valuation prime bound

end KourovkaPLength

#print axioms KourovkaPLength.pLengthAtMost_order_valuation
#print axioms KourovkaPLength.pLengthAtMost_of_sylow_card
