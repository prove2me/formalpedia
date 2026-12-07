-- Prove2me | solution 2 for AvramDividend.Classical.avram_bva21_original_restricted_real_time_ruin_singleton_null
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:07:36.800139+00:00
-- url     : https://prove2.me/submissions/455bccb5-a891-47e1-a7ef-981a897d6baf

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set AvramDividend.Classical
noncomputable section
theorem solution
    (T r : ℝ) :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
      (Set.Icc 0 T)) ({r} : Set ℝ) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
