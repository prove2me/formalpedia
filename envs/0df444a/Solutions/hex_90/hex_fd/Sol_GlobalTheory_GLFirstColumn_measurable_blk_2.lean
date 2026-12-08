-- Prove2me | solution 2 for GlobalTheory.GLFirstColumn.measurable_blk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:36:18.23305+00:00
-- url     : https://prove2.me/submissions/30cbff43-0265-4486-9bb1-314bbcdce982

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
theorem solution {k : ℕ} {α : Type*} [MeasurableSpace α] {u : α → Fin k → ℂ}
    {v : α → Fin k → Fin k → ℂ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun t => blk (u t) (v t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold blk; first | fun_prop | continuity | measurability | simp_all | aesop)
