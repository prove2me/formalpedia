-- Prove2me | solution 1 for RealPinwheel.FiveSixths.potential_base
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T05:16:44.545894+00:00
-- url     : https://prove2.me/submissions/c5c117d5-358c-4377-8b1c-7b0223239183

import Theorems.hex_cb.hex_c6.Thm_RealPinwheel_FiveSixths_bounded_potential_base
open RealPinwheel.FiveSixths
theorem solution (A : Instance 9) (hP : potential A ≤ (5 : ℝ) / 6) :
    Schedulable A.period := by
  obtain ⟨L, S, hL, hbound, hperiod, hvalid⟩ := bounded_potential_base A hP
  exact ⟨S, hvalid⟩
