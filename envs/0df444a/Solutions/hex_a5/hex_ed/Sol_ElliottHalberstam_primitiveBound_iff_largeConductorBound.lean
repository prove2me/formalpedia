-- Prove2me | solution 1 for ElliottHalberstam.primitiveBound_iff_largeConductorBound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:29:02.897195+00:00
-- url     : https://prove2.me/submissions/ae82807d-7128-4529-b855-9ab4ece9694b

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor
import Theorems.hex_49.hex_35.Thm_ElliottHalberstam_sum_abs_EPrimitive_sub_ELarge_saving

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {θ A B : ℝ}
    (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    (∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q ≤ C * x / Real.log x ^ A) ↔
      LargeConductorBound θ A B := by
  obtain ⟨K, hK, hb⟩ := sum_abs_EPrimitive_sub_ELarge_saving hA hB
  have he (x : ℝ) (hx : 2 < x) :
      |(∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q) -
        ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q| ≤
        K * x / Real.log x ^ A := by
    have hx1 : 1 ≤ x := by linarith
    have hf := Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ x) θ)
    have hQ : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      hf.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hθ.le).trans_eq (Real.rpow_one x))
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      (hb x hx _ _ (Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hx1) B)) hQ)
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (he x hx)).2]
  · rintro ⟨C, hC, hc⟩
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (he x hx)).1]
