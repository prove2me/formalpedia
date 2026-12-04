-- Prove2me | solution 1 for GlobalTheory.PowMatrixLinear.exists_torus_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:36:10.365837+00:00
-- url     : https://prove2.me/submissions/429a50f0-b7de-4aa9-ac42-010bd7f8a9e0

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusProj
import Definitions.hex_55.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearMatrixOfUnifPow
import Theorems.hex_18.hex_ee.Thm_GlobalTheory_PowMatrixLinear_torusEndOf_iff
import Theorems.hex_24.hex_b2.Thm_GlobalTheory_PowMatrixLinear_appTop_comp
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_splitTorusPointsEquiv_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PowMatrixLinear
attribute [local instance] GlobalTheory.PowMatrixLinear.splitTorus_isCommMonObj
namespace GlobalTheory.PowMatrixLinear
theorem _root_.solution {S : Scheme.{0}} {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    {j : ℕ} (xe : X' ≃+ (Fin j → X)) (pr : Fin j → (splitTorus S X' ⟶ splitTorus S X))
    (hpr : ∀ (i : Fin j) (χ : X), (pr i).left.appTop.hom (charUnit S X χ).val =
      (charUnit S X' (xe.symm (Pi.single i χ))).val)
    (h : Fin j → Fin j → X → X) (h' : X' →+ X')
    (hh : ∀ s χ l, xe (h' (xe.symm (Pi.single s χ))) l = h s l χ)
    (t : Fin j → Fin j → (splitTorus S X ⟶ splitTorus S X))
    (ht : ∀ s l, TorusEndOf X (h s l) (t s l)) :
    ∃ t' : splitTorus S X' ⟶ splitTorus S X', TorusEndOf X' h' t' ∧
      ∀ s, t' ≫ pr s = ∏ l, pr l ≫ t s l := by
  let E' := splitTorusPointsEquiv S X' (splitTorus S X')
  let E := splitTorusPointsEquiv S X (splitTorus S X')
  have hu : ∀ x, (E' (𝟙 _) (Multiplicative.ofAdd x)).val = (charUnit S X' x).val := fun x => by
    rw [splitTorusPointsEquiv_val]
    simp
  obtain ⟨t', ht'⟩ := E'.surjective ((E' (𝟙 _)).comp (AddMonoidHom.toMultiplicative h'))
  have key : ∀ x, t'.left.appTop.hom (charUnit S X' x).val = (charUnit S X' (h' x)).val := by
    intro x
    rw [← splitTorusPointsEquiv_val, ← hu]
    exact congrArg (fun φ => (φ (Multiplicative.ofAdd x)).val) ht'
  refine ⟨t', (torusEndOf_iff _ _).2 key, fun s => E.injective ?_⟩
  rw [map_prod]
  refine MonoidHom.ext fun χ => Units.ext ?_
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  have e : h' (xe.symm (Pi.single s χ)) = ∑ l, xe.symm (Pi.single l (h s l χ)) := by
    apply xe.injective
    rw [← map_sum, xe.apply_symm_apply, Finset.univ_sum_single]
    funext l
    exact hh s χ l
  rw [MonoidHom.finset_prod_apply, Units.coe_prod, splitTorusPointsEquiv_val, appTop_comp, hpr, key,
    e, ← hu, ofAdd_sum, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [hu, splitTorusPointsEquiv_val, appTop_comp, (torusEndOf_iff _ _).1 (ht s l), hpr]
end GlobalTheory.PowMatrixLinear
