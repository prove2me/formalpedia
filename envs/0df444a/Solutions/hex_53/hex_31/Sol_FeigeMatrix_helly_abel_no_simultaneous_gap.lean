-- Prove2me | solution 1 for FeigeMatrix.helly_abel_no_simultaneous_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:26:37.291846+00:00
-- url     : https://prove2.me/submissions/3ce1d30e-dcd2-4cea-81c9-c8468500ea10

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN
import Theorems.hex_df.hex_d1.Thm_FeigeMatrix_helly_abel_book_inequality

open FeigeMatrix

theorem solution (N a b x : Int)
    (hN : 0 < N) (ha0 : 0 <= a) (haN : a <= N) (hb0 : 0 <= b) (hbN : b <= N)
    (h1 : x * (N + b) < a * N) (h2 : (N - x) * (N + a) < b * N) :
    False := by
  have hNa : 0 < N + a := by omega
  have hNb : 0 < N + b := by omega
  have hm1 : x * (N + b) * (N + a) < a * N * (N + a) :=
    Int.mul_lt_mul_of_pos_right h1 hNa
  have hm2 : (N - x) * (N + a) * (N + b) < b * N * (N + b) :=
    Int.mul_lt_mul_of_pos_right h2 hNb
  have hcomm_lhs : (N - x) * (N + a) * (N + b) = (N - x) * (N + b) * (N + a) := by
    rw [Int.mul_assoc (N - x), Int.mul_comm (N + a) (N + b), ← Int.mul_assoc (N - x)]
  rw [hcomm_lhs] at hm2
  have hsum : x * (N + b) * (N + a) + (N - x) * (N + b) * (N + a) <
      a * N * (N + a) + b * N * (N + b) := by omega
  have hlhs : x * (N + b) * (N + a) + (N - x) * (N + b) * (N + a) =
      N * ((N + b) * (N + a)) := by
    rw [Int.mul_assoc x, Int.mul_assoc (N - x), ← Int.add_mul x (N - x)]
    have hx : x + (N - x) = N := by omega
    rw [hx]
  have hrhs : a * N * (N + a) + b * N * (N + b) = N * (a * (N + a) + b * (N + b)) := by
    rw [Int.mul_comm a N, Int.mul_comm b N, Int.mul_assoc N a, Int.mul_assoc N b, ← Int.mul_add]
  rw [hlhs, hrhs] at hsum
  have hcore : (N + b) * (N + a) - (a * (N + a) + b * (N + b)) =
      N * N + a * b - a * a - b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add a, Int.mul_add b]
    have hc1 : b * a = a * b := Int.mul_comm b a
    have hc2 : b * N = N * b := Int.mul_comm b N
    have hc3 : a * N = N * a := Int.mul_comm a N
    omega
  have hbook := helly_abel_book_inequality N a b ha0 haN hb0 hbN
  have hge : a * (N + a) + b * (N + b) <= (N + b) * (N + a) := by omega
  have hgeN : N * (a * (N + a) + b * (N + b)) <= N * ((N + b) * (N + a)) :=
    Int.mul_le_mul_of_nonneg_left hge (by omega)
  omega
