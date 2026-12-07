-- Prove2me | solution 2 for GlobalTheory.GLFirstColumn.continuous_detM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:01.45025+00:00
-- url     : https://prove2.me/submissions/78ce00c0-e9c7-45f2-b054-9d24dc018d11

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
