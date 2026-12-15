-- Prove2me | solution 1 for Helfgott.a1_piece_5_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:38.517026+00:00
-- url     : https://prove2.me/submissions/46981706-88ae-4c4c-974f-1a9274852835

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (21 : ℝ) ≤ L) (hLb : L ≤ 23) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 21.5
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 21) (sa := 4.58257) (m := 92.27709) (s := 40.24768)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 21) (b := 21.5) (u₁ := (2 + 0.9812)) (u₂ := (2 + 0.7401))
          (m := 92.27709) (by norm_num) haL h0
          (log_le_num 2 0.9812 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.7401 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 21) (b := 21.5) (u₃ := (3 + 0.7613))
          (rA := 4.74141) (rB := 5.99078) (rC := 4.51680) (rI := 4.46109)
          (rD := 6.55744) (w := 0.96172) (s := 40.24768) (by norm_num) haL h0
          (log_le_num 3 0.7613 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 22
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 21.5) (sa := 4.63680) (m := 96.13453) (s := 40.67243)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 21.5) (b := 22) (u₁ := (3 + 0.0061)) (u₂ := (2 + 0.7719))
          (m := 96.13453) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.0061 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.7719 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 21.5) (b := 22) (u₃ := (3 + 0.7843))
          (rA := 4.79384) (rB := 6.07367) (rC := 4.57181) (rI := 4.51679)
          (rD := 6.63325) (w := 0.96429) (s := 40.67243) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.7843 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 22.5
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 22) (sa := 4.69041) (m := 100.01861) (s := 41.09423)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 22) (b := 22.5) (u₁ := (3 + 0.0306)) (u₂ := (2 + 0.8027))
          (m := 100.01861) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.0306 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.8027 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 22) (b := 22.5) (u₃ := (3 + 0.8067))
          (rA := 4.84571) (rB := 6.15544) (rC := 4.62617) (rI := 4.57180)
          (rD := 6.70821) (w := 0.96679) (s := 41.09423) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.8067 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 22.5) (sa := 4.74341) (m := 103.92500) (s := 41.51318)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 22.5) (b := 23) (u₁ := (3 + 0.0544)) (u₂ := (2 + 0.8326))
          (m := 103.92500) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.0544 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.8326 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 22.5) (b := 23) (u₃ := (3 + 0.8287))
          (rA := 4.89703) (rB := 6.23614) (rC := 4.67990) (rI := 4.62616)
          (rD := 6.78233) (w := 0.96923) (s := 41.51318) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.8287 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
