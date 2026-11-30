-- Prove2me | solution 1 for GlobalTheory.T.smooth_monotone_cutoff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:04:59.019457+00:00
-- url     : https://prove2.me/submissions/50d93cd7-5e25-41e4-bad1-3d4da76ecc8f

import Mathlib
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMonotoneCutoffExists
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_21.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMonotoneCutoffExistsStatement
import Theorems.hex_eb.hex_61.Thm_GlobalTheory_CompanionTheory_SmoothCut_exists_smooth_antitone_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, deriv χ x ≤ 0) ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, x ≤ 0 → χ x = 1) ∧ ∀ x, 1 ≤ x → χ x = 0 := by
  first | exact @GlobalTheory.CompanionTheory.SmoothCut.exists_smooth_antitone_cut | exact GlobalTheory.CompanionTheory.SmoothCut.exists_smooth_antitone_cut | (intros; apply GlobalTheory.CompanionTheory.SmoothCut.exists_smooth_antitone_cut <;> assumption)
end _root_.GlobalTheory.T
