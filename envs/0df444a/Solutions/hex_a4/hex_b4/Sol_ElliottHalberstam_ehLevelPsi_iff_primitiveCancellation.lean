-- Prove2me | solution 1 for ElliottHalberstam.ehLevelPsi_iff_primitiveCancellation
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:29:03.000175+00:00
-- url     : https://prove2.me/submissions/53418f93-057a-4e42-9a81-d033aab56e78

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation
import Theorems.hex_f5.hex_d0.Thm_ElliottHalberstam_absorb
import Theorems.hex_64.hex_f5.Thm_ElliottHalberstam_sum_abs_EPsi_sub_EPrimitive_le

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution {θ : ℝ} (hθ : θ < 1) :
    EHLevelPsi θ ↔ PrimitiveCancellation θ := by
  have he (A : ℝ) (hA : 0 < A) :
      ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x →
        |(∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q) - ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q| ≤
          K * x / Real.log x ^ A := by
    obtain ⟨C, hC, hb⟩ := absorb 2 hθ hA
    refine ⟨3 * C, by positivity, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by linarith
    have hf := Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ x) θ)
    have hQ : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      hf.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hθ.le).trans_eq (Real.rpow_one x))
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_abs_EPsi_sub_EPrimitive_le hx hQ).trans ?_)
    calc
      _ ≤ 3 * Real.log x ^ 2 * x ^ θ := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = 3 * (Real.log x ^ 2 * x ^ θ) := by ring
      _ ≤ 3 * (C * (x / Real.log x ^ A)) := mul_le_mul_of_nonneg_left (hb x hx) (by norm_num)
      _ = _ := by ring
  constructor
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    obtain ⟨K, hK, hk⟩ := he A hA
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (hk x hx)).2]
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    obtain ⟨K, hK, hk⟩ := he A hA
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (hk x hx)).1]
