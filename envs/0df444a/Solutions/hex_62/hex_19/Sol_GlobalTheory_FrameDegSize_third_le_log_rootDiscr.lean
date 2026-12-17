-- Prove2me | solution 1 for GlobalTheory.FrameDegSize.third_le_log_rootDiscr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:51:43.763477+00:00
-- url     : https://prove2.me/submissions/f4d9744a-1e73-410c-982a-9e1ab26d1dee

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize
namespace GlobalTheory.FrameDegSize
theorem _root_.solution {E : Type} [Field E] [NumberField E] (h : 1 < Module.finrank ℚ E) :
    (1 : ℝ) / 3 ≤ Real.log (rootDiscr E) := by
  set n := Module.finrank ℚ E with hn
  have hπ := Real.pi_gt_three
  have h1 := abs_discr_ge h
  rw [← hn] at h1
  have hn2 : 2 ≤ n := h
  have hpow : (9 / 4 : ℝ) ≤ (Real.pi / 2) ^ n :=
    calc (9 / 4 : ℝ) ≤ (Real.pi / 2) ^ 2 := by nlinarith
      _ ≤ (Real.pi / 2) ^ n := pow_le_pow_right₀ (by linarith) hn2
  have hsplit : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ n = (4 / 9 * (Real.pi / 2) ^ n) * (3 / 2) ^ n := by
    rw [mul_assoc, ← mul_pow]; congr 2; ring
  have h2 : ((3 : ℝ) / 2) ^ n ≤ ((|discr E| : ℤ) : ℝ) := by
    refine le_trans ?_ (hsplit ▸ h1)
    have h0 : (0 : ℝ) ≤ (3 / 2) ^ n := by positivity
    have : (1 : ℝ) ≤ 4 / 9 * (Real.pi / 2) ^ n := by linarith
    nlinarith
  have hd : (0 : ℝ) < ((|discr E| : ℤ) : ℝ) := lt_of_lt_of_le (by positivity) h2
  unfold rootDiscr
  rw [← hn, Real.log_rpow hd]
  have h3 : (n : ℝ) * Real.log (3 / 2) ≤ Real.log ((|discr E| : ℤ) : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 3 / 2) (by norm_num)
    norm_num at this ⊢; linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [inv_mul_eq_div, le_div_iff₀ hnpos]
  nlinarith
end GlobalTheory.FrameDegSize
