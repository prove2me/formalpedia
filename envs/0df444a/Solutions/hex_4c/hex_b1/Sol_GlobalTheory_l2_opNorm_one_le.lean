-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:26:16.432133+00:00
-- url     : https://prove2.me/submissions/dae2b42b-af27-4013-990e-982d3ec65925

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_03.hex_b1.Thm_GlobalTheory_l2_opNorm_diagonal_sign_le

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
theorem _root_.solution : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← diagonal_one]
  exact l2_opNorm_diagonal_sign_le fun _ => Or.inl rfl
end GlobalTheory
