-- Prove2me | solution 1 for GlobalTheory.FrameDegSize.abs_re_logOm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:49:29.872144+00:00
-- url     : https://prove2.me/submissions/c10e2bdf-617a-4454-accc-953b6a96aa60

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_62.hex_19.Thm_GlobalTheory_FrameDegSize_third_le_log_rootDiscr
import Theorems.hex_0b.hex_1d.Thm_GlobalTheory_FrameDegSize_gamma_add_log_two_pi_le
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
theorem _root_.solution {E : Type} [Field E] [NumberField E] (h : 1 < Module.finrank ℚ E) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) :
    |(GlobalTheory.CM.logOm E χ).re| ≤ 13 * Real.log (rootDiscr E) + |(deriv χ.LFunction 1 / χ.LFunction 1).re| := by
  have hl := third_le_log_rootDiscr h
  have hg := gamma_add_log_two_pi_le
  have hγ : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hlp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hrd : 0 < rootDiscr E := by
    rcases (show (0 : ℝ) ≤ rootDiscr E by unfold rootDiscr; positivity).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hl; linarith
  have e : (GlobalTheory.CM.logOm E χ).re = Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - Real.log (rootDiscr E) -
      (deriv χ.LFunction 1 / χ.LFunction 1).re := by
    unfold GlobalTheory.CM.logOm
    rw [Complex.sub_re, Complex.ofReal_re, Real.log_div (by positivity) hrd.ne']
    ring
  rw [e]
  have ha := abs_nonneg (deriv χ.LFunction 1 / χ.LFunction 1).re
  have h1 := le_abs_self (deriv χ.LFunction 1 / χ.LFunction 1).re
  have h2 := neg_abs_le (deriv χ.LFunction 1 / χ.LFunction 1).re
  rw [abs_le]; constructor <;> nlinarith
end GlobalTheory.FrameDegSize
