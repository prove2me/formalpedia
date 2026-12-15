-- Prove2me | solution 1 for Helfgott.a1_piece_2_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:06.591845+00:00
-- url     : https://prove2.me/submissions/3dcb00d6-a04c-4a66-89cd-4e749e973b57

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (17.3 : ℝ) ≤ L) (hLb : L ≤ 18.3) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 17.55
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 17.3) (sa := 4.15932) (m := 62.71974) (s := 36.76640)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 17.3) (b := 17.55) (u₁ := (2 + 0.7574)) (u₂ := (2 + 0.4457))
          (m := 62.71974) (by norm_num) haL h0
          (log_le_num 2 0.7574 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.4457 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 17.3) (b := 17.55) (u₃ := (3 + 0.5583))
          (rA := 4.30476) (rB := 5.29051) (rC := 4.05604) (rI := 4.02509)
          (rD := 5.92453) (w := 0.93872) (s := 36.76640) (by norm_num) haL h0
          (log_le_num 3 0.5583 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 17.8
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 17.55) (sa := 4.18927) (m := 64.53745) (s := 36.99343)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 17.55) (b := 17.8) (u₁ := (2 + 0.7732)) (u₂ := (2 + 0.4671))
          (m := 64.53745) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 2 0.7732 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.4671 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 17.55) (b := 17.8) (u₃ := (3 + 0.5724))
          (rA := 4.33370) (rB := 5.33755) (rC := 4.08674) (rI := 4.05603)
          (rD := 5.96658) (w := 0.94033) (s := 36.99343) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.5724 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 18.05
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 17.8) (sa := 4.21900) (m := 66.36298) (s := 37.21943)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 17.8) (b := 18.05) (u₁ := (2 + 0.7887)) (u₂ := (2 + 0.4881))
          (m := 66.36298) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 2 0.7887 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.4881 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 17.8) (b := 18.05) (u₃ := (3 + 0.5863))
          (rA := 4.36245) (rB := 5.38419) (rC := 4.11721) (rI := 4.08673)
          (rD := 6.00833) (w := 0.94192) (s := 37.21943) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.5863 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 18.05) (sa := 4.24852) (m := 68.19587) (s := 37.44447)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 18.05) (b := 18.3) (u₁ := (2 + 0.8039)) (u₂ := (2 + 0.5087))
          (m := 68.19587) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 2 0.8039 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.5087 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 18.05) (b := 18.3) (u₃ := (3 + 0.6001))
          (rA := 4.39101) (rB := 5.43042) (rC := 4.14746) (rI := 4.11720)
          (rD := 6.04980) (w := 0.94350) (s := 37.44447) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.6001 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
