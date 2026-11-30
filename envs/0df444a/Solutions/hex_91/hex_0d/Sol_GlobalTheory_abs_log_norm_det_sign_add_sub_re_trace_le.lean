-- Prove2me | solution 1 for GlobalTheory.abs_log_norm_det_sign_add_sub_re_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:09.799307+00:00
-- url     : https://prove2.me/submissions/5b8c2e91-21ef-47a9-8d39-1ff9ac19abfa

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_fd.hex_ff.Thm_GlobalTheory_abs_log_norm_det_sign_add_sub_re_trace_le_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ}
    (hj : ∀ k, j k = 1 ∨ j k = -1) {E : Matrix n n ℂ} (hE : ‖E‖ < 1) :
    (diagonal j + E).det ≠ 0 ∧
      |Real.log ‖(diagonal j + E).det‖ - (diagonal j * E).trace.re| ≤
        Fintype.card n * ‖E‖ ^ 2 / (2 * (1 - ‖E‖)) :=
  abs_log_norm_det_sign_add_sub_re_trace_le_of_le hj le_rfl hE
end GlobalTheory
