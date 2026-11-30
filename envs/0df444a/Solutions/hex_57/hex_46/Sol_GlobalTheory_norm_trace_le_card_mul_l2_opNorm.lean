-- Prove2me | solution 1 for GlobalTheory.norm_trace_le_card_mul_l2_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:46:42.791749+00:00
-- url     : https://prove2.me/submissions/dd26d4d0-71e3-4bb0-a80b-49db6a2da963

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_norm_diag_le_l2_opNorm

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
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution (A : Matrix n n ℂ) :
    ‖A.trace‖ ≤ Fintype.card n * ‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖A‖ fun k _ => norm_diag_le_l2_opNorm A k).trans ?_
  simp
end GlobalTheory
