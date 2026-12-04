-- Prove2me | solution 1 for GlobalTheory.PowKernel.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:44:15.456819+00:00
-- url     : https://prove2.me/submissions/c250f2e0-0ac6-431a-99aa-88a92272654f

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_89.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowExt
import Theorems.hex_92.hex_2b.Thm_GlobalTheory_PowKernel_pow_ext
import Theorems.hex_66.hex_28.Thm_GlobalTheory_PowKernel_one_pr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PowKernel
namespace GlobalTheory.PowKernel
theorem _root_.solution : ∀ (S : Scheme.{0}) (T' T G' G B' B : Over S) [GrpObj T'] [GrpObj T] [GrpObj G'] [GrpObj G] [GrpObj B'] [GrpObj B] (j : ℕ) (pT : IsPowGrp T' T j) (p : IsPowGrp G' G j) (pB : IsPowGrp B' B j) (i : T ⟶ G) (q : G ⟶ B) (i' : T' ⟶ G') (q' : G' ⟶ B'), (∀ l, i' ≫ p.pr l = pT.pr l ≫ i) → (∀ l, q' ≫ pB.pr l = p.pr l ≫ q) → IsPullback i (toUnit T) q η[B] → IsPullback i' (toUnit T') q' η[B'] := by
  intro S T' T G' G B' B _ _ _ _ _ _ j pT p pB i q i' q' hi hq h

  have w : i' ≫ q' = toUnit T' ≫ η[B'] := by
    apply pow_ext pB
    intro l
    rw [Category.assoc, Category.assoc, hq l, one_pr pB l, ← Category.assoc, hi l,
      Category.assoc, h.w, ← Category.assoc, toUnit_unique (pT.pr l ≫ toUnit T) (toUnit T')]

  have key : ∀ (s : PullbackCone q' η[B']) (l : Fin j),
      (s.fst ≫ p.pr l) ≫ q = s.snd ≫ η[B] := by
    intro s l
    rw [Category.assoc, ← hq l, ← Category.assoc, s.condition, Category.assoc, one_pr pB l]
  have fac : ∀ (s : PullbackCone q' η[B']) (l : Fin j),
      Fan.IsLimit.lift pT.lim (fun l => h.lift (s.fst ≫ p.pr l) s.snd (key s l)) ≫ pT.pr l =
        h.lift (s.fst ≫ p.pr l) s.snd (key s l) :=
    fun s l => Fan.IsLimit.fac pT.lim _ l
  refine IsPullback.of_isLimit (c := PullbackCone.mk i' (toUnit T') w)
    (PullbackCone.IsLimit.mk w
      (fun s => Fan.IsLimit.lift pT.lim (fun l => h.lift (s.fst ≫ p.pr l) s.snd (key s l)))
      ?_ ?_ ?_)
  · intro s
    apply pow_ext p
    intro l
    rw [Category.assoc, hi l, ← Category.assoc, fac s l, h.lift_fst]
  · intro s
    exact toUnit_unique _ _
  · intro s m hm _
    apply pow_ext pT
    intro l
    rw [fac s l]
    apply h.hom_ext
    · rw [h.lift_fst, Category.assoc, ← hi l, ← Category.assoc, hm]
    · rw [h.lift_snd]
      exact toUnit_unique _ _
end GlobalTheory.PowKernel
