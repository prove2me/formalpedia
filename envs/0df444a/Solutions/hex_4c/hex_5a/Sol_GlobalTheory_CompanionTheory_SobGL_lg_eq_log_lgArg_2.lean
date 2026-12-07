-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SobGL.lg_eq_log_lgArg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:49.776708+00:00
-- url     : https://prove2.me/submissions/f71c3424-3529-4fbf-8f7c-6f4089c1c111

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL
theorem solution {n : ℕ} (y : Mat n) : lg y = Real.log (lgArg (y, y⁻¹)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
