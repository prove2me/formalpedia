-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JInitBnd.uniform_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:07:26.257661+00:00
-- url     : https://prove2.me/submissions/705aa5aa-55cc-420c-a31c-c47ad7f50c53

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Theorems.hex_27.hex_63.Thm_PositivityTheory_Rg_Rs_JInitBnd_pFin_diag
import Theorems.hex_f9.hex_27.Thm_PositivityTheory_Rg_Rs_JInitBnd_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_5b.hex_32.Thm_GlobalTheory_ConstTermGrowth_height_mul_left_le
import Theorems.hex_e3.hex_79.Thm_GlobalTheory_ConstTermGrowth_uniform_growth
import Theorems.hex_86.hex_0a.Thm_GlobalTheory_CuspQuot_IsTest_mul
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_47.hex_53.Thm_GlobalTheory_MeanDual_Carries_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_a0.hex_3c.Thm_GlobalTheory_OrbitTerm_FixesFirst_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JInitBnd
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.JInitBnd
theorem _root_.solution (φ : Sm E n) (hA : IsAutForm φ) :
    ∃ N0 : ℕ, ∀ g : GA E n, ∃ C : ℝ, ∀ y, ‖φ.1 (g * infGL E n y)‖ ≤ C * GlobalTheory.CuspRep.height y ^ N0 := by
  obtain ⟨ω0, hω0, -, t, -, hsieg⟩ := exists_siegelSet (K := E) n
  obtain ⟨C, N0, hC⟩ := GlobalTheory.ConstTermGrowth.uniform_growth φ hA.level hA.growth
    (hω0.mul (isCompact_maxCompact (K := E) (n := n)))
  refine ⟨N0, fun g => ?_⟩
  obtain ⟨γ, hmem⟩ := hsieg g
  obtain ⟨b, hb, a, ⟨r, hr, -, rfl⟩, k, hk, e⟩ := hmem
  obtain ⟨B, hB0, hB⟩ := GlobalTheory.ConstTermGrowth.height_mul_left_le (E := E)
    (isCompact_singleton (x := (mI k)⁻¹ * mI (diagUnits n fun i => posIdele (K := E) (r i) (hr i)) * mI k))
  refine ⟨|C| * B ^ N0, fun y => ?_⟩
  have e2 : φ.1 (g * infGL E n y) = φ.1 ((b * k) * infGL E n
      ((mI k)⁻¹ * mI (diagUnits n fun i => posIdele (K := E) (r i) (hr i)) * mI k * y)) := by
    rw [← hA.left γ (g * infGL E n y), ← mul_assoc (ratGL E n γ) g]
    change φ.1 (AdelicGLn.diagonal E n γ * g * infGL E n y) = _
    rw [e, key b _ k (pFin_diag r hr) y]
  rw [e2]
  have h1 := hC (b * k) (Set.mul_mem_mul hb hk)
    ((mI k)⁻¹ * mI (diagUnits n fun i => posIdele (K := E) (r i) (hr i)) * mI k * y)
  have h2 := hB _ rfl y
  have hy := one_le_height y
  have hcy := one_le_height ((mI k)⁻¹ * mI (diagUnits n fun i => posIdele (K := E) (r i) (hr i)) * mI k * y)
  calc _ ≤ _ := h1
    _ ≤ |C| * (B * GlobalTheory.CuspRep.height y) ^ N0 :=
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _) (abs_nonneg _)
    _ = |C| * B ^ N0 * GlobalTheory.CuspRep.height y ^ N0 := by ring
end PositivityTheory.Rg.Rs.JInitBnd
