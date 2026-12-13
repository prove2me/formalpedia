-- Prove2me | solution 2 for YM68EosTraceAnomalyCerts.torus_trace_anomaly_peak_and_monotone_pressure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:23.229183+00:00
-- url     : https://prove2.me/submissions/1397d631-f049-4a98-a730-82caf8a0874c

import Mathlib
import Definitions.hex_5a.hex_ea.Def_EosTraceAnomalyCerts_8RRVBW

open YM68EosTraceAnomalyCerts
theorem solution : checkTracePeakAndMonotoneP = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
