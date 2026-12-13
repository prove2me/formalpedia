-- Prove2me | solution 2 for QuantumWassersteinQEC.ghz_qubit_closed_form_table
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.764234+00:00
-- url     : https://prove2.me/submissions/5cae37ce-1599-4462-936a-7731a6f6b10a

import Mathlib
import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt
theorem solution :
    ([2, 3, 4, 5] : List Nat).all (fun n =>
      ghzQubitMismatchSum n == ghzQubitBinomMismatch n) = true ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List Nat).all (fun n =>
      2 * (ghzQubitBinomMismatch n + 1) ==
      n * (2 ^ n) - 2 * n * binom (n - 1) (n / 2) + 2) = true := by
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
