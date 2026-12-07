-- Prove2me | solution 2 for GlobalTheory.GLFirstColumn.of_mulM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:19.538973+00:00
-- url     : https://prove2.me/submissions/4d3a0f89-8eef-45e3-92d1-a65cc5cf7a78

import Mathlib
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.GLFirstColumn
theorem solution {m : ℕ} (x y : Fin m → Fin m → ℂ) :
    Matrix.of (mulM x y) = Matrix.of x * Matrix.of y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
