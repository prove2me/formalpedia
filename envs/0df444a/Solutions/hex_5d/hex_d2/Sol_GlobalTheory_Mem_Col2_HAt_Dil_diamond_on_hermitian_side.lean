-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.Dil.diamond_on_hermitian_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:30.851482+00:00
-- url     : https://prove2.me/submissions/3e9b405d-f7ff-446a-a19f-e0c20966ffa4

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_64.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinatesStatement
import Definitions.hex_90.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlaceStatement
import Definitions.hex_c8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevelsStatement
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrime
import Theorems.hex_d6.hex_fb.Thm_GlobalTheory_Mem_Col2_HAt_Dil_move_end
import Theorems.hex_64.hex_59.Thm_GlobalTheory_Mem_Col2_HAt_Dil_move_mid
import Theorems.hex_63.hex_a7.Thm_GlobalTheory_Mem_Col2_HAt_Dil_dilCl_of_crd
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_89.hex_eb.Thm_GlobalTheory_T_adelic_relation_classes_coordinates
import Theorems.hex_f2.hex_e4.Thm_GlobalTheory_T_exists_diamond_elements_step_levels
import Theorems.hex_57.hex_bf.Thm_GlobalTheory_T_levelFunctional_eq_of_classes_related_at_place
import Theorems.hex_23.hex_79.Thm_GlobalTheory_T_middleStep_oneLevel_projection_eq_chart_projection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.Dil
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Col2.HAt.Dil
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)) (F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)), (∀ u, I.StdF l Z u (F u) ∧ I.StdLvC l Z u (F u)) → CarH H F → ∀ u i v (a : (((I.rec7 l Z).mem u).A.Fv v)ˣ) (c : ((I.rec7 l Z).mem u).C.cls i), ∃ γ, i ≤ (I.rec7 l Z).R.m → DilCl (F u).atT (F u).lv i v a c γ ∧ AdOf H u i c (((I.rec7 l Z).fm u).dil i v a c) γ v := by
  intro B X I hOk hP l Z H F hF hC u i v a c
  by_cases hi : i ≤ (I.rec7 l Z).R.m
  swap
  · exact ⟨1, fun h => absurd h hi⟩
  obtain ⟨k, hk, hE, hM⟩ := GlobalTheory.T.exists_diamond_elements_step_levels I hOk hP l Z H F hF hC u i hi v a
  have core : ∃ γ : UJ (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) i hi),
      AdC (F u) i hi c (((I.rec7 l Z).fm u).dil i v a c) γ.1 ((F u).atT.eV v).1 ∧
      Formalism.L2.Forms.mulLat γ.1.1 (clsCrd (I.rec7 l Z) u i hi (((I.rec7 l Z).fm u).dil i v a c)) =
        clsCrd (I.rec7 l Z) u i hi c ∧
      ∀ (z : Formalism.L2.Forms.Ld (I.rec7 l Z) u i hi (((I.rec7 l Z).fm u).dil i v a c))
        (z' : Formalism.L2.Forms.Ld (I.rec7 l Z) u i hi c), z'.1 = γ.1.1 *ᵥ z.1 →
        ((I.rec7 l Z).fm u).fv i v _ (((F u).lv i hi).pr v _ z) =
          (a : ((I.rec7 l Z).mem u).A.Fv v) * ((I.rec7 l Z).fm u).fv i v c (((F u).lv i hi).pr v c z') := by
    by_cases h : i = 0 ∨ i = (I.rec7 l Z).R.m
    · obtain ⟨δ, hδ⟩ := hE h
      exact move_end (F u) i hi h v a c k hk δ hδ
    · have h1 : 1 ≤ i := by omega
      have h2 : i + 1 ≤ (I.rec7 l Z).R.m := by omega
      obtain ⟨δ, hδ⟩ := hM h1 h2 (H.chOf u i c)
      obtain ⟨γ, g1, g2, g3⟩ := move_mid (F u) i h1 h2 v a c k hk δ hδ
      refine ⟨γ, g1, g2, fun z z' e => ?_⟩
      have e1 := (GlobalTheory.T.middleStep_oneLevel_projection_eq_chart_projection I hOk hP l Z H F hF hC u i h1 h2 v _).1 z z rfl
      have e2 := (GlobalTheory.T.middleStep_oneLevel_projection_eq_chart_projection I hOk hP l Z H F hF hC u i h1 h2 v c).1 z' z' rfl
      have e3 := g3 z z' e
      rw [e1, e2] at e3
      exact e3
  obtain ⟨γ, g1, g2, g3⟩ := core
  exact ⟨gx i hi γ, fun _ => ⟨dilCl_of_crd (F u).atT (F u).lv i hi v a c γ g2 g3
    (fun v' hv' z z' e => GlobalTheory.T.levelFunctional_eq_of_classes_related_at_place I hOk hP l Z H F hF hC u i hi v v' c _ γ.1 g1 hv' z z' e),
    GlobalTheory.T.adelic_relation_classes_coordinates I hOk hP l Z H F hF hC u i hi v c _ γ g1⟩⟩
end GlobalTheory.Mem.Col2.HAt.Dil
