-- Prove2me | solution 3 for DrgCeilingBreakersTwistedGrassmann.witt_m24_and_sporadic_groups_curvatures
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:13.450802+00:00
-- url     : https://prove2.me/submissions/68971837-cc69-4cb2-ac5e-55a85e00a091

import Mathlib
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann
theorem solution :
    -- Witt M_24 near hexagon (759v, D=3, k=30, a1=1, c2=3): M > 0 => kappa = 1/4 + 1/759 = 763/3036
    parabolaMarginNum 759 30 1 3 = 53877 ∧
    -- Witt M_22 (330v, D=4, k=7, a1=0, c2=1): 4*(1 - (2*7 - 0)/4) = -10 => kappa = -5/2
    bsmDiffNum 330 7 0 1 0 = -3304 ∧
    (4 - (2 * 7 - 0)) = -10 ∧
    -- Livingstone J_1 (266v, D=4, k=11, a1=0, c2=1): 4*(1 - (2*11 - 0)/4) = -18 => kappa = -9/2
    bsmDiffNum 266 11 0 1 0 = -4792 ∧
    (4 - (2 * 11 - 0)) = -18 := by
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
