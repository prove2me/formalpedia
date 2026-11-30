-- Prove2me | solution 1 for GlobalTheory.re_dotProduct_diagonal_add_pos_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:13.66485+00:00
-- url     : https://prove2.me/submissions/8aee56e6-f811-4cd7-9698-b3efce847810

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_72.hex_81.Thm_GlobalTheory_le_re_dotProduct_diagonal_add_of_support
import Theorems.hex_dd.hex_fc.Thm_GlobalTheory_sum_norm_sq_pos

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
theorem _root_.solution {j : n → ℂ} {E : Matrix n n ℂ} (hE : ‖E‖ < 1)
    {x : n → ℂ} (hx0 : x ≠ 0) (hx : ∀ k, x k ≠ 0 → j k = 1) :
    0 < (x ⬝ᵥ (diagonal j + E) *ᵥ star x).re :=
  (mul_pos (by linarith) (sum_norm_sq_pos hx0)).trans_le
    (le_re_dotProduct_diagonal_add_of_support E hx)
end GlobalTheory
