-- Prove2me | solution 1 for HKOT23.GKKT.bernstein_dimension_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:51.092899+00:00
-- url     : https://prove2.me/submissions/24b00664-8922-453d-88d3-488cce784d40

import Mathlib
import Theorems.hex_89.hex_1c.Thm_HKOT23_GKKT_scaled_envelope_moment
import Theorems.hex_39.hex_06.Thm_HKOT23_GKKT_shifted_bernstein_exponential
section
set_option autoImplicit false

namespace HKOT23.GKKT

open MeasureTheory Set




theorem bounded_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hYm : Measurable Y) (B : ℝ) (hB : ∀ x, Y x ≤ B) :
    Integrable (fun x => Real.exp (Y x/512)) μ := by
  apply Integrable.of_bound ((hYm.div_const 512).exp.aestronglyMeasurable) (Real.exp (B/512))
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hB x) (by norm_num))

theorem bernstein_shift_bound {Ω : Type*} (R : Ω → ℝ) (B a : ℝ)
    (ha : 0 ≤ a) (hB : ∀ x, R x ≤ B) (n : ℕ) (x : Ω) :
    4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ)) ≤ 4*(a*max B 0) := by
  have hm : min ((R x)^2) (R x) ≤ max B 0 :=
    (min_le_right _ _).trans ((hB x).trans (le_max_left _ _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply max_le (mul_nonneg ha (le_max_right _ _))
  nlinarith [mul_le_mul_of_nonneg_left hm ha, Nat.cast_nonneg (α := ℝ) n]












end HKOT23.GKKT

end
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open MeasureTheory Set
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hRm : Measurable R)
    (B : ℝ) (hB : ∀ x, R x ≤ B) (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (a : ℝ) (ha : 320*(n:ℝ) ≤ a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < R x} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    (∫ x, (R x)^(2*p) ∂μ) ≤ 2*(320*(n:ℝ)/a)^p := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  let Z := fun x => 4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ))
  have hZ (x : Ω) : 0 ≤ Z x := mul_nonneg (by norm_num) (le_max_left _ _)
  have hα : 0 ≤ 320*(n:ℝ)/a := div_nonneg (by positivity) ha0.le
  have hα1 : 320*(n:ℝ)/a ≤ 1 := (div_le_one ha0).mpr ha
  have hZm : Measurable Z := by dsimp [Z]; fun_prop
  have hZB (x : Ω) : Z x ≤ 4*(a*max B 0) := HKOT23.GKKT.bernstein_shift_bound R B a ha0.le hB n x
  have hIntExp := HKOT23.GKKT.bounded_exp_integrable μ Z hZm (4*(a*max B 0)) hZB
  apply HKOT23.GKKT.scaled_envelope_moment μ R Z hR hZ hRm hIntExp n p hn hp _ hα hα1
  · intro x
    have heq : a*((320*(n:ℝ)/a)*(1+Z x/(1280*(n:ℝ))))=
        320*(n:ℝ)+Z x/4 := by
      field_simp [ne_of_gt ha0, ne_of_gt hn0] <;> ring
    have hbase := le_max_right 0 (a*min ((R x)^2) (R x)-320*(n:ℝ))
    have hz : Z x=4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ)) := rfl
    nlinarith
  · exact HKOT23.GKKT.shifted_bernstein_exponential μ R hR hRm B hB n hn a ha0 htail
