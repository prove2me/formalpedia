-- Prove2me | solution 2 for QuantumInertia.thm7_three_tier_strict_separation_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:00.541089+00:00
-- url     : https://prove2.me/submissions/77f62fac-ed4e-4548-8d3f-ae8ddeebce58

import Mathlib
import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG
theorem solution :
    (2 < 3 ∧ 3 < 4) ∧
    (4 < 5 ∧ 5 < 6) ∧
    (14 < 18 ∧ 18 < 21 ∧ 21 ≤ 24) := by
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
