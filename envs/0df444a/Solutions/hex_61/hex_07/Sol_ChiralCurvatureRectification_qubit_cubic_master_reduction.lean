-- Prove2me | solution 1 for ChiralCurvatureRectification.qubit_cubic_master_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:01:36.204007+00:00
-- url     : https://prove2.me/submissions/68888ae4-895a-41e0-a89f-c13ed2d856ce

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (u x y z r1 r2 r3 : Int)
    (hsum : r1 + r2 + r3 = 0) (hle12 : r1 ≤ r2) (hle23 : r2 ≤ r3) :
    (u * (u * u - y * y) - (-x) * ((-x) * u - (-z) * (-y)) + (-z) * ((-x) * (-y) - u * (-z)) =
      u * u * u - (x * x + y * y + z * z) * u - 2 * x * y * z) ∧
    ((x * x + y * y + z * z) * (x * x + y * y + z * z) * (x * x + y * y + z * z) ≥
      27 * (x * y * z) * (x * y * z)) ∧
    (r3 ≤ 2 * (-r1) ∧ -r1 ≤ 2 * r3) := by
  refine ⟨by grind, ?_, by omega⟩
  have hsq : ∀ t : Int, t * t ≥ 0 := fun t => by
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -t := by omega
      have := Int.mul_nonneg hn hn
      grind
  have ha : x * x ≥ 0 := hsq x
  have hb : y * y ≥ 0 := hsq y
  have hc : z * z ≥ 0 := hsq z
  -- Exact symmetric sum-of-squares identity for a = x^2, b = y^2, c = z^2:
  -- 2 * ((a + b + c)^3 - 27 a b c)
  --   = (a + b + c) * ((a - b)^2 + (b - c)^2 + (c - a)^2)
  --     + 6 * (a * (b - c)^2 + b * (c - a)^2 + c * (a - b)^2).
  let a := x * x
  let b := y * y
  let c := z * z
  have hid : 2 * ((a + b + c) * (a + b + c) * (a + b + c) - 27 * (a * b * c)) =
      (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) +
      6 * (a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b))) := by
    grind
  have h1 : (a - b) * (a - b) ≥ 0 := hsq (a - b)
  have h2 : (b - c) * (b - c) ≥ 0 := hsq (b - c)
  have h3 : (c - a) * (c - a) ≥ 0 := hsq (c - a)
  have ht0 : (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) ≥ 0 :=
    Int.mul_nonneg (by dsimp only [a, b, c]; omega) (by omega)
  have ht1 : a * ((b - c) * (b - c)) ≥ 0 := Int.mul_nonneg ha h2
  have ht2 : b * ((c - a) * (c - a)) ≥ 0 := Int.mul_nonneg hb h3
  have ht3 : c * ((a - b) * (a - b)) ≥ 0 := Int.mul_nonneg hc h1
  have habc : 27 * (x * y * z) * (x * y * z) = 27 * (a * b * c) := by dsimp only [a, b, c]; grind
  have hsum_eq : (x * x + y * y + z * z) = a + b + c := rfl
  rw [habc, hsum_eq]
  omega
