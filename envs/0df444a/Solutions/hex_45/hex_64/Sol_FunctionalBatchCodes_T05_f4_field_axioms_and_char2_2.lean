-- Prove2me | solution 2 for FunctionalBatchCodes.T05_f4_field_axioms_and_char2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.08549+00:00
-- url     : https://prove2.me/submissions/a7ad9cf6-f005-4810-843d-5c290c9b36ac

import Mathlib
import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes
theorem solution :
    (∀ a b : Fin 4, f4Add a b = f4Add b a) ∧
    (∀ a b c : Fin 4, f4Add (f4Add a b) c = f4Add a (f4Add b c)) ∧
    (∀ a : Fin 4, f4Add a a = 0) ∧
    (∀ a b c : Fin 4, f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c)) ∧
    (∀ a : Fin 4, a ≠ 0 → f4Mul a (f4Inv a) = 1) := by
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
