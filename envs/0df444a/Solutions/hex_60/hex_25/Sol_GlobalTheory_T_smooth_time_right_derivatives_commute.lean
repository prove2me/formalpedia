-- Prove2me | solution 1 for GlobalTheory.T.smooth_time_right_derivatives_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:30:00.583766+00:00
-- url     : https://prove2.me/submissions/1e77b274-5186-4f54-b368-91e204432cea

import Mathlib
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_63.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommuteStatement
import Theorems.hex_13.hex_bf.Thm_GlobalTheory_CompanionTheory_WaveSpd_sm_calculus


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
theorem _root_.solution : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (u : ℝ → Mat n → W), Sm u → Sm (dt u) ∧ (∀ X : Mat n, Sm (Rt X u)) ∧ (∀ s, ContDiffOn ℝ ∞ (u s) (GLs n)) ∧ (∀ y ∈ GLs n, ContDiff ℝ ∞ fun s => u s y) ∧ ∀ (X : Mat n) (s : ℝ), ∀ y ∈ GLs n, dt (Rt X u) s y = Rr X (dt u s) y := by
  first | exact @GlobalTheory.CompanionTheory.WaveSpd.sm_calculus | exact GlobalTheory.CompanionTheory.WaveSpd.sm_calculus | (intros; apply GlobalTheory.CompanionTheory.WaveSpd.sm_calculus <;> assumption)
end _root_.GlobalTheory.T
