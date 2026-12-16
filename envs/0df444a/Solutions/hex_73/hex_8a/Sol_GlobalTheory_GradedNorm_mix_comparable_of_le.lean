-- Prove2me | solution 1 for GlobalTheory.GradedNorm.mix_comparable_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:34:37.64254+00:00
-- url     : https://prove2.me/submissions/8eaa3249-03d4-46af-b536-a669a85de9b0

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_20.hex_df.Thm_GlobalTheory_interp_metric_close
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedNorm
open Matrix GlobalTheory.LieMet
namespace GlobalTheory.GradedNorm
theorem _root_.solution {n : ℕ} {B B₀ : Matrix (Fin n) (Fin n) ℂ} {s r R κ C : ℝ} (hB : B.PosDef)
    (hB₀ : B₀.PosDef) (hr : 1 ≤ r) (hrR : r ≤ Real.sqrt R) (hR : 2 ≤ R) (hC : 0 ≤ C) (hκ : 2 * C + 2 < κ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : 1 - s ≤ (r / R) ^ κ) (hle : (((r ^ C : ℝ) : ℂ) • B - B₀).PosSemidef) :
    ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • B - mix s B₀ B).PosSemidef ∧
      ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • mix s B₀ B - B).PosSemidef := by
  obtain ⟨h1, h2⟩ := GlobalTheory.interp_metric_close n B B₀ s r R κ C hB hB₀.posSemidef hr hrR (by linarith) hC hκ
    (sub_nonneg.2 hs.2) hs' hle
  have hmix : mix s B₀ B = ((s : ℝ) : ℂ) • B + (((1 - s : ℝ)) : ℂ) • B₀ := add_comm _ _
  rw [← hmix] at h1 h2
  have hR0 : 0 < R := by linarith
  have hq : 0 < 1 - R⁻¹ := by
    have : R⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one two_pos hR
    linarith
  set m : ℝ := (1 - R⁻¹)⁻¹ with hm
  have hm1 : m * (1 - R⁻¹) = 1 := inv_mul_cancel₀ hq.ne'
  have hm2 : 0 ≤ m - (1 + R⁻¹) := by
    have key : (1 + R⁻¹) * (1 - R⁻¹) ≤ 1 := by nlinarith [sq_nonneg R⁻¹]
    have e : m - (1 + R⁻¹) = m * (1 - (1 + R⁻¹) * (1 - R⁻¹)) := by linear_combination (1 + R⁻¹) * hm1
    rw [e]
    exact mul_nonneg (by positivity) (sub_nonneg.2 key)
  constructor
  · have e : (m : ℂ) • B - mix s B₀ B = ((m - (1 + R⁻¹) : ℝ) : ℂ) • B + ((((1 + R⁻¹ : ℝ)) : ℂ) • B - mix s B₀ B) := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rw [e]
    exact (hB.posSemidef.smul (Complex.zero_le_real.2 hm2)).add h1
  · have e : (m : ℂ) • mix s B₀ B - B = (m : ℂ) • (mix s B₀ B - (((1 - R⁻¹ : ℝ)) : ℂ) • B) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, hm1, Complex.ofReal_one, one_smul]
    rw [e]
    exact h2.smul (Complex.zero_le_real.2 (by positivity))
end GlobalTheory.GradedNorm
