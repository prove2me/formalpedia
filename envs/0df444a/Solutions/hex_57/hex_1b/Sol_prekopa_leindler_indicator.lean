-- Prove2me | solution 1 for prekopa_leindler_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:22:07.168134+00:00
-- url     : https://prove2.me/submissions/09d5a712-ba53-4ba5-8d9b-88366eb014c3

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Definitions.hex_24.hex_a2.Def_Isoperimetric_BrunnMinkowski
import Theorems.hex_52.hex_1e.Thm_prekopa_leindler


set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution
    {d : ℕ} {θ : ℝ} {A B : Set (Fin (d + 1) → ℝ)}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hA_measurable : MeasurableSet A) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B))
    : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * volume A^(1-θ) * volume B^θ ≤ volume (A + B) := by
  have : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ x, (A.indicator fun _ ↦ (1 : ENNReal)) x)^(1-θ)
      * (∫⁻ x, (B.indicator fun _ ↦ (1 : ENNReal)) x)^θ
      ≤ ∫⁻ x, ((A + B).indicator fun _ ↦ (1 : ENNReal)) x := prekopa_leindler ⟨
    hθ0, hθ1, by measurability, by measurability, by measurability, by
    show ∀ (x y : Fin (d + 1) → ℝ),
      ((A.indicator fun _ ↦ (1 : ENNReal)) x) ^ (1 - θ)
      * ((B.indicator fun _ ↦ (1 : ENNReal)) y) ^ θ
      ≤ ((A + B).indicator fun _ ↦ (1 : ENNReal)) (x + y)
    intro x y
    unfold indicator
    simp_all only [ite_pow, ENNReal.one_rpow, sub_pos, ENNReal.zero_rpow_of_pos, mul_ite, mul_one,
      mul_zero]
    split
    · split
      · split
        · rfl
        · expose_names; exact False.elim (h_2 (add_mem_add h_1 h))
      · simp only [zero_le]
    simp only [zero_le]⟩
  simp_all
