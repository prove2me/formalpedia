-- Prove2me | solution 2 for SignedHermitianBN.cert_odd_antihole_and_cubic_trace_constants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:15.483609+00:00
-- url     : https://prove2.me/submissions/192714f4-3d0a-4e1c-af14-554594aa82bd

import Mathlib
import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5
theorem solution :
    ((4 : Int) * 1 + 1) % 5 = 0 ∧
    ((4 : Int) * 5 + 1) % 7 = 0 ∧
    ((4 : Int) * 2 + 1) % 9 = 0 ∧
    ((4 : Int) * 8 + 1) % 11 = 0 ∧
    ((4 : Int) * 3 + 1) % 13 = 0 ∧
    (2236067 * 2236067 : Int) < 5 * 1000000 * 1000000 ∧
    (5 * 1000000 * 1000000 : Int) < 2236068 * 2236068 ∧
    (125992 * 125992 * 125992 : Int) < 2 * 100000 * 100000 * 100000 ∧
    (2 * 100000 * 100000 * 100000 : Int) < 125993 * 125993 * 125993 ∧
    (200000 * 125993 : Int) < 111503 * (125992 + 100000) := by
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
