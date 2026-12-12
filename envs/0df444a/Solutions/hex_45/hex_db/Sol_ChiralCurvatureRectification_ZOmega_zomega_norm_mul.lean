-- Prove2me | solution 1 for ChiralCurvatureRectification.ZOmega.zomega_norm_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:01:02.387456+00:00
-- url     : https://prove2.me/submissions/0b01c4ab-0139-44e5-9ac2-32a96af022bf

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (x y : ZOmega) :
    normSq (mul x y) = normSq x * normSq y ∧
    mul x (conj x) = ⟨normSq x, 0⟩ ∧
    normSq x ≥ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold normSq mul
    grind
  · unfold mul conj normSq
    have h1 : x.a * (x.a - x.b) - x.b * (-x.b) = x.a * x.a - x.a * x.b + x.b * x.b := by grind
    have h2 : x.a * (-x.b) + x.b * (x.a - x.b) - x.b * (-x.b) = 0 := by grind
    cases x
    simp only [h1, h2]
  · unfold normSq
    have h4 : 4 * (x.a * x.a - x.a * x.b + x.b * x.b) =
        (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by grind
    have hsq1 : (2 * x.a - x.b) * (2 * x.a - x.b) ≥ 0 := by
      rcases Int.le_total 0 (2 * x.a - x.b) with h | h
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -(2 * x.a - x.b) := by omega
        have := Int.mul_nonneg hneg hneg
        grind
    have hsq2 : x.b * x.b ≥ 0 := by
      rcases Int.le_total 0 x.b with h | h
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -x.b := by omega
        have := Int.mul_nonneg hneg hneg
        grind
    omega
