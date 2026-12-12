-- Prove2me | solution 1 for NonTracialAsymmetricBsm.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:18:06.910137+00:00
-- url     : https://prove2.me/submissions/d21492fb-b4ba-4432-991d-c108ee9ac621

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := by grind
    rw [← hsq]
    exact Int.mul_nonneg h' h'
