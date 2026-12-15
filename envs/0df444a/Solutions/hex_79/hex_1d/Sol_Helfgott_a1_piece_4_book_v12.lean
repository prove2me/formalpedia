-- Prove2me | solution 1 for Helfgott.a1_piece_4_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:35.625217+00:00
-- url     : https://prove2.me/submissions/68398c5d-fad7-4d55-8194-ecd642dcb97d

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (19.5 : ℝ) ≤ L) (hLb : L ≤ 21) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 19.875
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 19.5) (sa := 4.41588) (m := 79.91006) (s := 38.84250)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 19.5) (b := 19.875) (u₁ := (2 + 0.8951)) (u₂ := (2 + 0.6293))
          (m := 79.91006) (by norm_num) haL h0
          (log_le_num 2 0.8951 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.6293 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 19.5) (b := 19.875) (u₃ := (3 + 0.6827))
          (rA := 4.56683) (rB := 5.71310) (rC := 4.33318) (rI := 4.28968)
          (rD := 6.30477) (w := 0.95288) (s := 38.84250) (by norm_num) haL h0
          (log_le_num 3 0.6827 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 20.25
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 19.875) (sa := 4.45813) (m := 82.73937) (s := 39.16936)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 19.875) (b := 20.25) (u₁ := (2 + 0.9156)) (u₂ := (2 + 0.6560))
          (m := 82.73937) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 2 0.9156 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.6560 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 19.875) (b := 20.25) (u₃ := (3 + 0.7014))
          (rA := 4.60771) (rB := 5.77836) (rC := 4.37624) (rI := 4.33317)
          (rD := 6.36397) (w := 0.95499) (s := 39.16936) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.7014 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 20.625
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 20.25) (sa := 4.50000) (m := 85.58365) (s := 39.49422)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 20.25) (b := 20.625) (u₁ := (2 + 0.9357)) (u₂ := (2 + 0.6820))
          (m := 85.58365) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 2 0.9357 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.6820 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 20.25) (b := 20.625) (u₃ := (3 + 0.7197))
          (rA := 4.64822) (rB := 5.84290) (rC := 4.41887) (rI := 4.37623)
          (rD := 6.42262) (w := 0.95705) (s := 39.49422) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.7197 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 20.625) (sa := 4.54147) (m := 88.44307) (s := 39.81725)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 20.625) (b := 21) (u₁ := (2 + 0.9555)) (u₂ := (2 + 0.7073))
          (m := 88.44307) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 2 0.9555 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.7073 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 20.625) (b := 21) (u₃ := (3 + 0.7377))
          (rA := 4.68838) (rB := 5.90673) (rC := 4.46110) (rI := 4.41886)
          (rD := 6.48075) (w := 0.95907) (s := 39.81725) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.7377 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
