import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace KourovkaPLength

open Subgroup

private theorem normal_top_step {G : Type} [Group G] (N : Subgroup G) [N.Normal] :
    (N.subgroupOf (⊤ : Subgroup G)).Normal := inferInstance

private theorem pLengthAtMost_zero_of_coprime_order {G : Type} [Group G]
    {p : ℕ} (prime : p.Prime) (order : (Nat.card G).Coprime p) :
    pLengthAtMost p 0 G := by
  by_cases trivial : (⊥ : Subgroup G) = ⊤
  · exact ⟨0, fun _ => ⊤, rfl, trivial.symm, by simp, by simp⟩
  let C (i : ℕ) : Subgroup G := if i = 0 then ⊤ else ⊥
  have notDiv : ¬ p ∣ Nat.card G := by
    intro d
    exact prime.ne_one (Nat.dvd_one.mp (order.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) d))
  refine ⟨1, C, by simp [C], by simp [C], ?_, ?_⟩
  · intro i hi
    have : i = 0 := by omega
    subst i
    change (⊥ : Subgroup G) < ⊤ ∧ ((⊥ : Subgroup G).subgroupOf ⊤).Normal ∧
      (((⊥ : Subgroup G).relIndex ⊤).Coprime p ∨
        ∃ j, (⊥ : Subgroup G).relIndex ⊤ = p ^ j)
    exact ⟨bot_lt_iff_ne_bot.mpr (Ne.symm trivial), normal_top_step _,
      Or.inl (by simpa using order)⟩
  · simp [C, Finset.range_one, notDiv]

private theorem pLengthAtMost_one_of_p_power_order {G : Type} [Group G]
    {p e : ℕ} (power : Nat.card G = p ^ e) : pLengthAtMost p 1 G := by
  by_cases trivial : (⊥ : Subgroup G) = ⊤
  · exact ⟨0, fun _ => ⊤, rfl, trivial.symm, by simp, by simp⟩
  let C (i : ℕ) : Subgroup G := if i = 0 then ⊤ else ⊥
  refine ⟨1, C, by simp [C], by simp [C], ?_, ?_⟩
  · intro i hi
    have : i = 0 := by omega
    subst i
    change (⊥ : Subgroup G) < ⊤ ∧ ((⊥ : Subgroup G).subgroupOf ⊤).Normal ∧
      (((⊥ : Subgroup G).relIndex ⊤).Coprime p ∨ ∃ j, (⊥ : Subgroup G).relIndex ⊤ = p ^ j)
    rw [relIndex_bot_left, card_top]
    exact ⟨bot_lt_iff_ne_bot.mpr (Ne.symm trivial), normal_top_step _, Or.inr ⟨e, power⟩⟩
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range 1)

/-- A normal Hall p-prime subgroup gives a single counted factor. -/
theorem pLengthAtMost_one_of_normal_hall_complement {G : Type} [Group G] [Finite G]
    {p e : ℕ} (prime : p.Prime) (N : Subgroup G) [N.Normal]
    (order : (Nat.card N).Coprime p) (index : N.index = p ^ e) :
    pLengthAtMost p 1 G := by
  by_cases trivial : N = ⊤
  · subst N
    rw [card_top] at order
    obtain ⟨n, C, first, last, steps, count⟩ := pLengthAtMost_zero_of_coprime_order prime order
    exact ⟨n, C, first, last, steps, count.trans (by decide)⟩
  by_cases bottom : N = ⊥
  · subst N
    exact pLengthAtMost_one_of_p_power_order (by simpa using index)
  let C (i : ℕ) : Subgroup G := if i = 0 then ⊤ else if i = 1 then N else ⊥
  have notDiv : ¬ p ∣ Nat.card N := by
    intro d
    exact prime.ne_one (Nat.dvd_one.mp (order.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) d))
  refine ⟨2, C, by simp [C], by simp [C], ?_, ?_⟩
  · intro i hi
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl | rfl
    · exact ⟨by simpa [C] using (lt_top_iff_ne_top.mpr trivial : N < ⊤),
        by simpa [C] using normal_top_step N, Or.inr ⟨e, by simpa [C] using index⟩⟩
    · exact ⟨by simpa [C] using (bot_lt_iff_ne_bot.mpr bottom : ⊥ < N),
        by simp [C],
        Or.inl (by simpa [C] using order)⟩
  · classical
    apply (Finset.card_le_card (t := ({0} : Finset ℕ)) ?_).trans (by simp)
    intro i member
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp member).1
    have dvd := (Finset.mem_filter.mp member).2
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl | rfl
    · simp
    · exact (notDiv (by simpa [C] using dvd)).elim

/-- Subgroups of a finite group with a normal Hall p-prime subgroup also have
p-length at most one, including any normal closure in the frozen question. -/
theorem subgroup_pLengthAtMost_one_of_normal_hall_complement
    {G : Type} [Group G] [Finite G] {p e : ℕ} (prime : p.Prime)
    (N : Subgroup G) [N.Normal] (order : (Nat.card N).Coprime p)
    (index : N.index = p ^ e) (H : Subgroup G) : pLengthAtMost p 1 H := by
  let L := N.subgroupOf H
  have orderL : (Nat.card L).Coprime p := by
    let f : L →* N := (H.subtype.comp L.subtype).codRestrict N fun g => g.property
    have inj : Function.Injective f := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun g : N => (g : G)) h))
    exact order.coprime_dvd_left (Subgroup.card_dvd_of_injective f inj)
  have divides : L.index ∣ N.index := N.relIndex_dvd_index_of_normal H
  rw [index] at divides
  obtain ⟨e', _, h⟩ := (Nat.dvd_prime_pow prime).mp divides
  exact pLengthAtMost_one_of_normal_hall_complement prime L orderL h

end KourovkaPLength

#print axioms KourovkaPLength.subgroup_pLengthAtMost_one_of_normal_hall_complement
