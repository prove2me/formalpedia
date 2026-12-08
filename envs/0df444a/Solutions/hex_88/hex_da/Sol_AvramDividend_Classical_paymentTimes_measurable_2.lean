-- Prove2me | solution 2 for AvramDividend.Classical.paymentTimes_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:04.064944+00:00
-- url     : https://prove2.me/submissions/68e45f73-abdb-4d2f-8d06-cca664a31093

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
theorem solution (σ : ℝ≥0∞) :
    MeasurableSet (paymentTimes σ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold paymentTimes; first | fun_prop | continuity | measurability | simp_all | aesop)
