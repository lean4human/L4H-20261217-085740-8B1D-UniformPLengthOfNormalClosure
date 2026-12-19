# Counting p-factors by the order of a Sylow subgroup

For any descending chain from a finite group $G$ to the trivial subgroup, the product of the successive indices equals $|G|$. If $k$ of the indices are divisible by $p$, then $p^k$ divides $|G|$. For prime $p$, this shows that every chain allowed by the frozen definition of $p$-length contributes at most $v_p(|G|)$ counted factors. In particular, the existence of such a chain and a Sylow $p$-subgroup of order $p^r$ give the bound $r$.

For $S_4$ at $p=2$, the chain $S_4>A_4>V_4>1$ has successive indices $2,3,4$. Two of the indices are divisible by $2$, and $2^2$ divides $24$. The Sylow subgroup has order $8$, so the valuation bound is three. [Earlier sharp example](https://github.com/lean4human/L4H-20261217-085740-8B1D-UniformPLengthOfNormalClosure/issues/2)

As a structural special case, suppose a finite $p$-soluble group $H$ has a normal elementary abelian subgroup $V$ of order $p^d$ with $C_H(V)=V$. Conjugation embeds $H/V$ in $\mathrm{GL}(d,p)$. Counting the ordered bases gives the product $\prod_{i=0}^{d-1}(p^d-p^i)$, with $p$-valuation $d(d-1)/2$. Lagrange's theorem gives $v_p(|H|)\le d(d+1)/2$. The same bound applies to every $p$-soluble subgroup of $H$, including a normal closure as in Kourovka 21.64. This application is a written argument.

Compile the frozen `lean/targets/proposition/Target.lean` as `Target.olean` on the Lean search path. Lean 4.35.0 checked `OrderValuation.lean` at trust level zero with warnings treated as errors using Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The uniform bound in terms of exponent alone remains open. Developed in Codex with GPT-6 and shared under CC BY 4.0. [Frozen target](https://github.com/lean4human/L4H-20261217-085740-8B1D-UniformPLengthOfNormalClosure/blob/3e3d386a5af4f1ab06a1daa1fa0f624b844f4031/lean/targets/proposition/Target.lean)

## Normal Hall complements

If a finite group has a normal Hall p-prime subgroup N, Lean verifies
that every subgroup H has p-length at most one. The intersection of H
with N is normal in H and has order prime to p. Its index divides the
index of N in the whole group, so it is a power of p. The chain through
that intersection has at most one step divisible by p. If the
intersection is the whole subgroup or the trivial subgroup, the chain
omits the repeated term.

This gives the bound one for the normal closures in the frozen
question when the ambient group has a normal Hall p-prime subgroup,
for every exponent and prime. For example, at p equal to two the
order-three subgroup of the symmetric group on three letters is a
normal Hall complement. The nontrivial two-primary subgroup has
p-length exactly one.

In the same Lean environment, replay with the following command
after building the frozen target.

~~~sh
lean --trust=0 -DwarningAsError=true HallComplement.lean
~~~
