-- Prove2me | solution 2 for DistanceLaplacianBrouwerCore.cert_midpoint_clique_violations
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.071036+00:00
-- url     : https://prove2.me/submissions/cded7740-0bcd-497e-99ef-2621bd02ac1f

import Mathlib
import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore
theorem solution :
    let diagGap (M h a : Nat) : Bool :=
      let p := M - h
      let lhs := 6 * ((2 * h - 1) * p * p - p)
      let rhs := 2 * h * (2 * h + 1) * (2 * h + 2) + 3 * a * (a - 1) + 6 * a * (h * h + 3 * h + 1)
      lhs > rhs
    diagGap 10 2 10 = true ∧
    diagGap 20 3 37 = true ∧
    diagGap 50 6 157 = true := by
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
