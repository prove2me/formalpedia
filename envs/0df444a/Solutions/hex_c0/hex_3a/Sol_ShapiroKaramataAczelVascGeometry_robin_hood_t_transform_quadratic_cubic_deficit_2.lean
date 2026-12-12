-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.robin_hood_t_transform_quadratic_cubic_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:16:50.919303+00:00
-- url     : https://prove2.me/submissions/ae341b29-b41f-4ee4-baa0-3618f4b22efe

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (u v x₁ x₂ : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let W := u + v;
    let xp := u * x₁ + v * x₂;
    let yp := v * x₁ + u * x₂;
    W ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - (xp ^ 2 + yp ^ 2) = 2 * u * v * (x₁ - x₂) ^ 2 ∧
    xp ^ 2 + yp ^ 2 ≤ W ^ 2 * (x₁ ^ 2 + x₂ ^ 2) ∧
    W ^ 3 * (x₁ ^ 3 + x₂ ^ 3) - (xp ^ 3 + yp ^ 3) = 3 * u * v * W * (x₁ + x₂) * (x₁ - x₂) ^ 2 ∧
    (0 ≤ x₁ + x₂ → xp ^ 3 + yp ^ 3 ≤ W ^ 3 * (x₁ ^ 3 + x₂ ^ 3)) := by
  dsimp only
  have hq : (u + v) ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - ((u * x₁ + v * x₂) ^ 2 + (v * x₁ + u * x₂) ^ 2)
      = 2 * u * v * (x₁ - x₂) ^ 2 := by grind
  have hc : (u + v) ^ 3 * (x₁ ^ 3 + x₂ ^ 3) - ((u * x₁ + v * x₂) ^ 3 + (v * x₁ + u * x₂) ^ 3)
      = 3 * u * v * (u + v) * (x₁ + x₂) * (x₁ - x₂) ^ 2 := by grind
  have hq_nn : 0 ≤ 2 * u * v * (x₁ - x₂) ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hv) (sq_nonneg_int _)
  refine ⟨hq, by omega, hc, ?_⟩
  intro hsum
  have hc_nn : 0 ≤ 3 * u * v * (u + v) * (x₁ + x₂) * (x₁ - x₂) ^ 2 :=
    Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hv) (by omega)) hsum)
      (sq_nonneg_int _)
  omega
