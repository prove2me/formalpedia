-- Prove2me | solution 2 for AvramDividend.Classical.avram_p4_d_dividend_original_paymentTimes_measurableSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:57.373624+00:00
-- url     : https://prove2.me/submissions/0d1964d1-8135-45ca-a1c8-f73f76711b8f

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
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
