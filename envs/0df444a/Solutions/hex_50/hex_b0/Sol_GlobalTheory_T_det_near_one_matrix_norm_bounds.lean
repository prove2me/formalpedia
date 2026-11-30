-- Prove2me | solution 1 for GlobalTheory.T.det_near_one_matrix_norm_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:16.065823+00:00
-- url     : https://prove2.me/submissions/dcde65aa-64e8-43ae-80e4-404b37e4ede1

import Mathlib
import Definitions.hex_30.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBounds
import Mathlib
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBoundsStatement
import Theorems.hex_2f.hex_fa.Thm_GlobalTheory_det_near_one_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ), (∀ i j, ‖A i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ ε) → (n : ℝ) * ε ≤ 1 / 2 → (1 / 2 : ℝ) ^ n ≤ ‖A.det‖ ∧ ‖A.det‖ ≤ 2 ^ n := by
  first | exact @GlobalTheory.det_near_one_bounds | exact GlobalTheory.det_near_one_bounds | (intros; apply GlobalTheory.det_near_one_bounds <;> assumption)
end _root_.GlobalTheory.T
