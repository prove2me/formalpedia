-- Prove2me | solution 2 for AvramDividend.Classical.barrierFuturePaymentTimes_measurableSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:57.427098+00:00
-- url     : https://prove2.me/submissions/0da7f43b-85ea-4a2f-b607-e4ae317e9215

import Mathlib
import Theorems.hex_c2.hex_06.Thm_AvramDividend_Classical_levyPath_bddAbove_Icc
import Theorems.hex_60.hex_9e.Thm_AvramDividend_Classical_barrierStrategy_ruinTime_post_firstUpcrossing_add_shifted_badClock
import Theorems.hex_a4.hex_f9.Thm_AvramDividend_Classical_shiftedSup_dividendMeasure_zero_nonpositive_of_levy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Theorems.hex_f4.hex_c6.Thm_AvramDividend_Classical_levy_finiteStopping_killedDiscount_futureReward_factor_rightCont
import Theorems.hex_72.hex_23.Thm_AvramDividend_Classical_levy_finiteStopping_stoppedFuturePath_measurable
import Theorems.hex_23.hex_72.Thm_AvramDividend_Classical_firstBadClock_shift_of_no_early_breach
import Theorems.hex_a7.hex_a9.Thm_AvramDividend_Classical_riskProcess_post_firstUpcrossing_ruin_iff
import Theorems.hex_88.hex_10.Thm_AvramDividend_Classical_dividendValue_barrierStrategy_expected_shifted_stoppedReward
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
