-- Prove2me | solution 1 for GlobalTheory.PowOLinear.torusEndOf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:42.664914+00:00
-- url     : https://prove2.me/submissions/6f01ee61-28a2-4be3-8569-f496c54f1668

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProductUniformizationTorusIsPowerStatement
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowPullbackHomExt
import Theorems.hex_16.hex_47.Thm_GlobalTheory_PowOLinear_res_pullU_val
import Theorems.hex_24.hex_eb.Thm_GlobalTheory_PowOLinear_charUnit_zero
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_SplitTorusHom_appTop_comp
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_SplitTorusHom_charUnit_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
open GlobalTheory
open GlobalTheory.PowOLinear
namespace GlobalTheory.PowOLinear
theorem _root_.solution {S : Scheme.{0}} {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {j : ℕ}
    (xe : X' ≃+ (Fin j → X)) (pr : Fin j → (splitTorus S X' ⟶ splitTorus S X))
    (hpr : ∀ (i : Fin j) (χ : X),
      res (fun x _ => show (pr i).left.base x ∈ (⊤ : TopologicalSpace.Opens _) from trivial)
        (pullU (pr i).left ⊤ (charUnit S X χ)) = charUnit S X' (xe.symm (Pi.single i χ)))
    (h : X →+ X) (h' : X' →+ X') (hh : ∀ x i, xe (h' x) i = h (xe x i))
    (t : splitTorus S X ⟶ splitTorus S X) (ht : TorusEndOf X h t)
    (t' : splitTorus S X' ⟶ splitTorus S X') (htt : ∀ i, t' ≫ pr i = pr i ≫ t) :
    TorusEndOf X' h' t' := by
  have hpr' : ∀ i χ, (pr i).left.appTop.hom (charUnit S X χ).val =
      (charUnit S X' (xe.symm (Pi.single i χ))).val := fun i χ =>
    (res_pullU_val (pr i) χ _).symm.trans (congrArg Units.val (hpr i χ))
  have ht' : ∀ χ, t.left.appTop.hom (charUnit S X χ).val = (charUnit S X (h χ)).val := fun χ =>
    (res_pullU_val t χ _).symm.trans (congrArg Units.val (ht χ))
  have key : ∀ y : Fin j → X, t'.left.appTop.hom (charUnit S X' (xe.symm y)).val =
      (charUnit S X' (h' (xe.symm y))).val := by
    intro y
    induction y using Pi.single_induction with
    | zero => rw [map_zero, map_zero, charUnit_zero, map_one]
    | add u v hu hv =>
      rw [map_add, map_add, SplitTorusHom.charUnit_add, SplitTorusHom.charUnit_add, map_mul, hu, hv]
    | single i χ =>
      have e : h' (xe.symm (Pi.single i χ)) = xe.symm (Pi.single i (h χ)) := by
        apply xe.injective
        funext k
        rw [hh, xe.apply_symm_apply, xe.apply_symm_apply]
        by_cases hk : k = i
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [e, ← hpr', ← hpr', ← SplitTorusHom.appTop_comp, htt, SplitTorusHom.appTop_comp, ht']
  intro x
  apply Units.ext
  refine (res_pullU_val t' x _).trans ?_
  have := key (xe x)
  rwa [xe.symm_apply_apply] at this
end GlobalTheory.PowOLinear
