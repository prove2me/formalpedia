-- Prove2me | solution 1 for GlobalTheory.CurvInterp.le_of_sq_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:19:21.114902+00:00
-- url     : https://prove2.me/submissions/548bacf3-407d-4818-a3e7-7f97cf00b2db

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CurvInterp
theorem _root_.solution {N a : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a) (h : N ^ 2 ≤ a * N) : N ≤ a := by
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0]; exact ha
  · exact le_of_mul_le_mul_right (by nlinarith) h0
end GlobalTheory.CurvInterp
