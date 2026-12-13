-- Prove2me | solution 2 for D4TrialityDuality.d4_scale_invariant_continuum_amplification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:18.902994+00:00
-- url     : https://prove2.me/submissions/5761dd7e-b758-453a-a9a3-988ca3be08bc

import Mathlib
import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality
theorem solution :
    (d4Triangles.foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0) = 48 ∧
    (d4Squares.filter isPlanarSq).foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0 = 16 ∧
    (d4Squares.filter isCrossBlockSq).foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0 = 32 ∧
    16 * 1 * 9 = 2 * 18 * 4 ∧
    8 * 1 * 3 = 2 * 6 * 2 ∧
    (2 * 24 + 6) * 4 = 9 * 24 := by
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
