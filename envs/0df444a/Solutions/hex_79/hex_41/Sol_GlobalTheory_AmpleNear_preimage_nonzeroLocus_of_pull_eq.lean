-- Prove2me | solution 1 for GlobalTheory.AmpleNear.preimage_nonzeroLocus_of_pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:43.095532+00:00
-- url     : https://prove2.me/submissions/35e37d86-b5d3-40da-8895-01c1e10f7970

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_6c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
import Definitions.hex_de.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSectionLiftFibreNoFirstCohomologyStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_AbLaw_SecOn_coord_pullLE
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_47.hex_76.Thm_GlobalTheory_nonzeroLocus_secScale
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw TopologicalSpace
open GlobalTheory GlobalTheory.AmpleNear
variable {Y Y₀ : Scheme.{0}} {R K : Type} [CommRing R] [Field K]
namespace GlobalTheory.AmpleNear
theorem _root_.solution {f : Y ⟶ Spec (CommRingCat.of R)}
    {f₀ : Y₀ ⟶ Spec (CommRingCat.of K)} {π : Y₀ ⟶ Y} {g : R →+* K}
    (w : π ≫ f = f₀ ≫ Spec.map (CommRingCat.ofHom g)) (M : LB Y) (x : SecOnR f M ⊤)
    (x₀ : SecOnR f₀ (M.pull π) ⊤) {c : K} (hc : c ≠ 0)
    (h : SecOnR.pull M w ⊤ ⊤ le_top x = c • x₀) :
    π ⁻¹ᵁ nonzeroLocus (SecOnR.topEquiv f M x) =
      nonzeroLocus (SecOnR.topEquiv f₀ (M.pull π) x₀) := by
  have e₁ : SecOnR.topEquiv f₀ (M.pull π) (SecOnR.pull M w ⊤ ⊤ le_top x) =
      secPull (SecOnR.topEquiv f M x) π := by
    refine DVR.SecOps.sec_ext fun i => ?_
    refine (congrArg (rs Y₀ _) (SecOn.coord_pullLE π le_top x i)).trans ?_
    change (π.appLE _ _ _ ≫ Y₀.presheaf.map _).hom _ = (Y.presheaf.map _ ≫ π.appLE _ _ _).hom _
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    rfl
  have e₂ : SecOnR.topEquiv f₀ (M.pull π) (c • x₀) =
      DVR.SecOps.secScale (cst f₀ ⊤ c) (SecOnR.topEquiv f₀ (M.pull π) x₀) := by
    rw [SecOnR.smul_def, map_smul]
    rfl
  rw [← nonzeroLocus_secPull, ← e₁, h, e₂, nonzeroLocus_secScale,
    Scheme.basicOpen_of_isUnit _ (hc.isUnit.map _), top_inf_eq]
end GlobalTheory.AmpleNear
