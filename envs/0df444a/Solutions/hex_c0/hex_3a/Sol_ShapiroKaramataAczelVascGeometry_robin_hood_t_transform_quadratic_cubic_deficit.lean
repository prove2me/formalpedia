-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.robin_hood_t_transform_quadratic_cubic_deficit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:14:11.399141+00:00
-- url     : https://prove2.me/submissions/8473413a-c11e-4db5-b561-61986afe6e41

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (u v x₁ x₂ : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let W := u + v;
    let xp := u * x₁ + v * x₂;
    let yp := v * x₁ + u * x₂;
    W ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - (xp ^ 2 + yp ^ 2) = 2 * u * v * (x₁ - x₂) ^ 2 ∧
    xp ^ 2 + yp ^ 2 ≤ W ^ 2 * (x₁ ^ 2 + x₂ ^ 2) ∧
    W ^ 3 * (x₁ ^ 3 + x₂ ^ 3) - (xp ^ 3 + yp ^ 3) = 3 * u * v * W * (x₁ + x₂) * (x₁ - x₂) ^ 2 ∧
    (0 ≤ x₁ + x₂ → xp ^ 3 + yp ^ 3 ≤ W ^ 3 * (x₁ ^ 3 + x₂ ^ 3)) := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  intro W xp yp
  have i1 : W ^ 2 * (x₁ ^ 2 + x₂ ^ 2) - (xp ^ 2 + yp ^ 2) = 2 * u * v * (x₁ - x₂) ^ 2 := by grind
  have i2 : W ^ 3 * (x₁ ^ 3 + x₂ ^ 3) - (xp ^ 3 + yp ^ 3) = 3 * u * v * W * (x₁ + x₂) * (x₁ - x₂) ^ 2 := by grind
  have uv := Int.mul_nonneg hu hv
  have hW : 0 ≤ W := by omega
  have n1 : 0 ≤ 2 * u * v * (x₁ - x₂) ^ 2 := by
    have := Int.mul_nonneg uv (sq (x₁ - x₂)); grind
  refine ⟨i1, by omega, i2, fun hs => ?_⟩
  have n2 : 0 ≤ 3 * u * v * W * (x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    have := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg uv hW) hs) (sq (x₁ - x₂)); grind
  omega
