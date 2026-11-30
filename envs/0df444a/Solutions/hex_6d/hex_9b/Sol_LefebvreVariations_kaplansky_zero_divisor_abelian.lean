-- Prove2me | solution 1 for LefebvreVariations.kaplansky_zero_divisor_abelian
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T23:56:13.007374+00:00
-- url     : https://prove2.me/submissions/0e94421f-f1e2-4686-a43a-3a68eba59084

import Mathlib

/-- A torsion-free commutative group has two unique products: it embeds in its divisible hull,
a `ℚ`-vector space, which has `TwoUniqueSums`. -/
theorem twoUniqueProds_of_commGroup_isMulTorsionFree (G : Type) [CommGroup G]
    [IsMulTorsionFree G] : TwoUniqueProds G :=
  TwoUniqueProds.of_injective_mulHom
    (MonoidHom.toMulHom (AddMonoidHom.toMultiplicative
      (DivisibleHull.coeAddMonoidHom (Additive G))))
    (DivisibleHull.coe_injective (M := Additive G)) inferInstance

theorem solution (K : Type) [Field K] (G : Type) [CommGroup G]
    (hG : ∀ g : G, IsOfFinOrder g → g = 1) : NoZeroDivisors (MonoidAlgebra K G) := by
  have : IsMulTorsionFree G := .of_not_isOfFinOrder fun a ha h => ha (hG a h)
  have := twoUniqueProds_of_commGroup_isMulTorsionFree G
  infer_instance
