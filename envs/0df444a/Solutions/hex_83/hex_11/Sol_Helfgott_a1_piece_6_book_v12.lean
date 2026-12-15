-- Prove2me | solution 1 for Helfgott.a1_piece_6_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:41.308066+00:00
-- url     : https://prove2.me/submissions/ec4ba283-4163-4f24-98cd-1bb857719fff

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (23 : ℝ) ≤ L) (hLb : L ≤ 25.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 23.625
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 23) (sa := 4.79583) (m := 108.84093) (s := 42.03511)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 23) (b := 23.625) (u₁ := (3 + 0.0835)) (u₂ := (2 + 0.8687))
          (m := 108.84093) (by norm_num) haL h0
          (log_le_num 3 0.0835 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.8687 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 23) (b := 23.625) (u₃ := (3 + 0.8555))
          (rA := 4.96044) (rB := 6.33557) (rC := 4.74620) (rI := 4.67989)
          (rD := 6.87387) (w := 0.97221) (s := 42.03511) (by norm_num) haL h0
          (log_le_num 3 0.8555 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 24.25
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 23.625) (sa := 4.86055) (m := 113.79168) (s := 42.55078)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 23.625) (b := 24.25) (u₁ := (3 + 0.1117)) (u₂ := (2 + 0.9036))
          (m := 113.79168) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.1117 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.9036 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 23.625) (b := 24.25) (u₃ := (3 + 0.8817))
          (rA := 5.02304) (rB := 6.43346) (rC := 4.81160) (rI := 4.74619)
          (rD := 6.96420) (w := 0.97510) (s := 42.55078) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.8817 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 24.875
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 24.25) (sa := 4.92442) (m := 118.77698) (s := 43.06244)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 24.25) (b := 24.875) (u₁ := (3 + 0.1392)) (u₂ := (2 + 0.9373))
          (m := 118.77698) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.1392 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.9373 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 24.25) (b := 24.875) (u₃ := (3 + 0.9071))
          (rA := 5.08487) (rB := 6.52989) (rC := 4.87611) (rI := 4.81159)
          (rD := 7.05337) (w := 0.97790) (s := 43.06244) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.9071 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 24.875) (sa := 4.98748) (m := 123.79407) (s := 43.57038)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 24.875) (b := 25.5) (u₁ := (3 + 0.1659)) (u₂ := (2 + 0.9699))
          (m := 123.79407) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.1659 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.9699 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 24.875) (b := 25.5) (u₃ := (3 + 0.9319))
          (rA := 5.14596) (rB := 6.62491) (rC := 4.93978) (rI := 4.87610)
          (rD := 7.14143) (w := 0.98063) (s := 43.57038) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.9319 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
