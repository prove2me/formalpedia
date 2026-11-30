-- Prove2me | solution 1 for WeightedCacheParameters.log_bankArg_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:02:00.720137+00:00
-- url     : https://prove2.me/submissions/00eb4363-4fb1-4839-a512-57d839936a3f

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
noncomputable section
namespace WeightedCacheParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
private theorem log_two_raw :
    (693147180559945309 / 1000000000000000000 : ℝ) ≤ Real.log (2 / 1 : ℝ) ∧ Real.log (2 / 1 : ℝ) ≤ (69314718055994531 / 100000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(1 / 3 : ℝ)| < 1) 20
  have heq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = (2 / 1 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]
private theorem log_bankArg_lower_raw :
    (194413244396031453 / 1000000000000000000 : ℝ) ≤ Real.log (151824763140233107 / 125000000000000000 : ℝ) ∧ Real.log (151824763140233107 / 125000000000000000 : ℝ) ≤ (97206622198015727 / 500000000000000000 : ℝ) := by
  have h := Real.sum_range_sub_log_div_le
    (by norm_num : |(26824763140233107 / 276824763140233107 : ℝ)| < 1) 20
  have heq : (1 + (26824763140233107 / 276824763140233107 : ℝ)) / (1 - (26824763140233107 / 276824763140233107 : ℝ)) = (151824763140233107 / 125000000000000000 : ℝ) := by norm_num
  rw [heq] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]
end WeightedCacheParameters
set_option autoImplicit false
noncomputable section
open WeightedCacheParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace WeightedCacheParameters
theorem _root_.solution :
    (194413244396031453 / 1000000000000000000 : ℝ) ≤ Real.log ((151824763140233107 / 125000000000000000 : ℝ)) ∧ Real.log ((151824763140233107 / 125000000000000000 : ℝ)) ≤ (38882648879206291 / 200000000000000000 : ℝ) := by
  have h := log_bankArg_lower_raw
  have ht := log_two_raw
  have heq : ((151824763140233107 / 125000000000000000 : ℝ)) = (151824763140233107 / 125000000000000000 : ℝ) / (2 : ℝ) ^ 0 := by norm_num []
  rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, ht.1, ht.2]
end WeightedCacheParameters
