-- Prove2me | solution 1 for Helfgott.a1_piece_0_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:00.313817+00:00
-- url     : https://prove2.me/submissions/ef1c6035-a39e-4092-9b64-b02f35be33a1

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (15.6 : ℝ) ≤ L) (hLb : L ≤ 16.4) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 15.8
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 15.6) (sa := 3.94968) (m := 50.22142) (s := 35.14393)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 15.6) (b := 15.8) (u₁ := (2 + 0.6397)) (u₂ := (2 + 0.2812))
          (m := 50.22142) (by norm_num) haL h0
          (log_le_num 2 0.6397 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.2812 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 15.6) (b := 15.8) (u₃ := (3 + 0.4532))
          (rA := 4.09645) (rB := 4.94868) (rC := 3.83425) (rI := 3.80807)
          (rD := 5.62139) (w := 0.92658) (s := 35.14393) (by norm_num) haL h0
          (log_le_num 3 0.4532 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 16
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 15.8) (sa := 3.97492) (m := 51.62893) (s := 35.33217)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 15.8) (b := 16) (u₁ := (2 + 0.6539)) (u₂ := (2 + 0.3014))
          (m := 51.62893) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 2 0.6539 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.3014 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 15.8) (b := 16) (u₃ := (3 + 0.4658))
          (rA := 4.12079) (rB := 4.98893) (rC := 3.86024) (rI := 3.83424)
          (rD := 5.65686) (w := 0.92805) (s := 35.33217) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.4658 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 16.2
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 16) (sa := 4) (m := 53.04319) (s := 35.51956)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 16) (b := 16.2) (u₁ := (2 + 0.6679)) (u₂ := (2 + 0.3213))
          (m := 53.04319) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 2 0.6679 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.3213 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 16) (b := 16.2) (u₃ := (3 + 0.4782))
          (rA := 4.14499) (rB := 5.02886) (rC := 3.88606) (rI := 3.86023)
          (rD := 5.69210) (w := 0.92948) (s := 35.51956) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.4782 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 16.2) (sa := 4.02492) (m := 54.46056) (s := 35.70625)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 16.2) (b := 16.4) (u₁ := (2 + 0.6816)) (u₂ := (2 + 0.3407))
          (m := 54.46056) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 2 0.6816 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.3407 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 16.2) (b := 16.4) (u₃ := (3 + 0.4905))
          (rA := 4.16905) (rB := 5.06848) (rC := 3.91171) (rI := 3.88605)
          (rD := 5.72713) (w := 0.93091) (s := 35.70625) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.4905 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
