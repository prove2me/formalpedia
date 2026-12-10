-- Prove2me | solution 1 for MitoAtpModulationCert.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:57:54.97593+00:00
-- url     : https://prove2.me/submissions/8f8ecf8f-29cb-4b0f-8fd9-61d54288e981

theorem solution (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -x := by omega
    have hm := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hm
    exact hm
