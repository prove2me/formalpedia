-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:27:41.417237+00:00
-- url     : https://prove2.me/submissions/fe3398af-ba28-4add-99be-9a9d5443db0d

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_52.hex_07.Thm_GlobalTheory_l2_opNorm_map_star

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
theorem _root_.solution (A : Matrix m n ℂ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose A, ← l2_opNorm_map_star Aᵀ]
  rfl
end GlobalTheory
