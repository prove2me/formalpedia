-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.sum1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:05:06.335469+00:00
-- url     : https://prove2.me/submissions/d4cf70a0-8f3a-44de-a0dc-97931a2b1eca

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_f3.hex_37.Thm_EigenvalueLocalizationRootGeometry_sum1_le
import Theorems.hex_23.hex_ac.Thm_EigenvalueLocalizationRootGeometry_sum1_zero

open EigenvalueLocalizationRootGeometry

theorem solution {f : Nat → Int} (n : Nat) (h : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) :
    0 ≤ sum1 f n := by
  calc (0 : Int) = sum1 (fun _ => 0) n := (sum1_zero n).symm
    _ ≤ sum1 f n := sum1_le n h
