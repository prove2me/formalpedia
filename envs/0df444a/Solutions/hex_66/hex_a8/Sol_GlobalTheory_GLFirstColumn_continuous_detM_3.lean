-- Prove2me | solution 3 for GlobalTheory.GLFirstColumn.continuous_detM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:21.979589+00:00
-- url     : https://prove2.me/submissions/7b3bd6b3-c2da-4450-806f-11cfc57f2b83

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
theorem solution {m : ℕ} : Continuous fun x : Fin m → Fin m → ℂ => (Matrix.of x).det := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Matrix.of; try unfold det; first | fun_prop | continuity | measurability | simp_all | aesop)
