-- Prove2me | solution 1 for GlobalTheory.FrameDegSize.abs_half_sub_mul_logOm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:21:02.242421+00:00
-- url     : https://prove2.me/submissions/90ef7331-dae0-47a6-9305-e57e93df422b

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_62.hex_19.Thm_GlobalTheory_FrameDegSize_third_le_log_rootDiscr
import Theorems.hex_55.hex_13.Thm_GlobalTheory_FrameDegSize_abs_re_logOm_le
import Theorems.hex_84.hex_51.Thm_GlobalTheory_FrameDegSize_rootDiscr_host
import Theorems.hex_02.hex_b6.Thm_GlobalTheory_FrameDegSize_one_lt_finrank_host
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (p q : ℕ) :
    haveI : NeZero D.host.d := ⟨D.host.hyp.2.1.ne_zero⟩
    |((p : ℝ) - q) / 2 * (GlobalTheory.CM.logOm D.host.E (Formalism.BasicNotions.chiK D)).re| ≤
      7 * ((p : ℝ) + q) * (Real.log D.host.rdE + |Formalism.BasicNotions.dlogL D 1|) := by
  haveI : NeZero D.host.d := ⟨D.host.hyp.2.1.ne_zero⟩
  have h := abs_re_logOm_le (one_lt_finrank_host D) (Formalism.BasicNotions.chiK D)
  rw [rootDiscr_host] at h
  have hl := third_le_log_rootDiscr (one_lt_finrank_host D)
  rw [rootDiscr_host] at hl
  have hdl : (deriv (Formalism.BasicNotions.chiK D).LFunction 1 / (Formalism.BasicNotions.chiK D).LFunction 1).re = Formalism.BasicNotions.dlogL D 1 := rfl
  rw [hdl] at h
  have hpq : |((p : ℝ) - q) / 2| ≤ ((p : ℝ) + q) / 2 := by
    rw [abs_div, abs_two]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have : |(p : ℝ) - q| ≤ p + q := by rw [abs_le]; constructor <;> linarith
    exact div_le_div_of_nonneg_right this (by norm_num)
  have hs : (0 : ℝ) ≤ (p : ℝ) + q := by positivity
  have ha := abs_nonneg (Formalism.BasicNotions.dlogL D 1)
  rw [abs_mul]
  calc |((p : ℝ) - q) / 2| * |(GlobalTheory.CM.logOm D.host.E (Formalism.BasicNotions.chiK D)).re|
      ≤ ((p : ℝ) + q) / 2 * (13 * Real.log D.host.rdE + |Formalism.BasicNotions.dlogL D 1|) :=
        mul_le_mul hpq h (abs_nonneg _) (by positivity)
    _ ≤ 7 * ((p : ℝ) + q) * (Real.log D.host.rdE + |Formalism.BasicNotions.dlogL D 1|) := by nlinarith
end GlobalTheory.FrameDegSize
