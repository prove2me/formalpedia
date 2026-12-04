-- Prove2me | solution 1 for MinModulusMission.ordered_window_uniform_ratio_cap
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T20:14:59.215727+00:00
-- url     : https://prove2.me/submissions/d69fb0ac-4767-4e8e-ad98-0679b62071e1

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
An obstruction to improving Lemma B by changing only the ordered windows.
The three normalized event masses for cardinality types (1,0), (1,1),
and (1,2) satisfy a weighted pointwise inequality. It survives arbitrary
probability averaging, so a uniform type ratio cannot exceed 16/15.
This restricts a proof method; it is not a counterexample to Lemma B.
-/

set_option autoImplicit false
open MeasureTheory

namespace WindowObstruction

theorem balanced_mass (L U : ℝ) :
    4 * (L * (1 - L) + ∫ t in L..U, (1 - t)) =
      4 * U - 2 * U ^ 2 - 2 * L ^ 2 := by
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul, mul_one]
  ring

theorem negative_mass (L U : ℝ) :
    8 * (L ^ 2 * (1 - L) + ∫ t in L..U, 2 * t * (1 - t)) =
      8 * U ^ 2 - (16 / 3 : ℝ) * U ^ 3 - (8 / 3 : ℝ) * L ^ 3 := by
  have he (t : ℝ) : 2 * t * (1 - t) = 2 * t - 2 * t ^ 2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

theorem cubic_monotone {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    8 * u ^ 2 - (16 / 3 : ℝ) * u ^ 3 ≤ 8 * v ^ 2 - (16 / 3 : ℝ) * v ^ 3 := by
  have hv0 : 0 ≤ v := hu.trans huv
  have hu1 : u ≤ 1 := huv.trans hv
  have hp : 0 ≤ (v - u) *
      (2 * v * (1 - v) + 2 * u * (1 - u) + v * (1 - u) + u * (1 - v)) :=
    mul_nonneg (sub_nonneg.mpr huv) (by positivity)
  nlinarith

/-- The windows for excess -1, 0, 1 are ordered from left to right. -/
theorem pointwise_cap (Lminus Uminus Lzero Uzero Lplus : ℝ)
    (h : 0 ≤ Lminus ∧ Lminus ≤ Uminus ∧ Uminus ≤ Lzero ∧
      Lzero ≤ Uzero ∧ Uzero ≤ Lplus ∧ Lplus ≤ 1) :
    2 * (2 * (1 - Lplus)) +
    2 * (4 * Uzero - 2 * Uzero ^ 2 - 2 * Lzero ^ 2) +
    (8 * Uminus ^ 2 - (16 / 3 : ℝ) * Uminus ^ 3 - (8 / 3 : ℝ) * Lminus ^ 3) ≤
      16 / 3 := by
  obtain ⟨hs, hsu, hux, hxy, hyz, hz⟩ := h
  have hu : 0 ≤ Uminus := hs.trans hsu
  have hx : 0 ≤ Lzero := hu.trans hux
  have hx1 : Lzero ≤ 1 := hxy.trans (hyz.trans hz)
  have hm := cubic_monotone hu hux hx1
  have hp : 0 ≤ (2 * Lzero - 1) ^ 2 * (4 * Lzero + 1) := by positivity
  have hq := sq_nonneg (2 * Uzero - 1)
  have hs3 := pow_nonneg hs 3
  nlinarith

/-- Every probability mixture of ordered windows has uniform type ratio at most 16/15. -/
theorem averaged_type_cap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Lminus Uminus Lzero Uzero Lplus : Ω → ℝ)
    (horder : ∀ x, 0 ≤ Lminus x ∧ Lminus x ≤ Uminus x ∧ Uminus x ≤ Lzero x ∧
      Lzero x ≤ Uzero x ∧ Uzero x ≤ Lplus x ∧ Lplus x ≤ 1)
    (h10 : Integrable (fun x => 2 * (1 - Lplus x)) μ)
    (h11 : Integrable (fun x => 4 * Uzero x - 2 * (Uzero x) ^ 2 - 2 * (Lzero x) ^ 2) μ)
    (h12 : Integrable (fun x => 8 * (Uminus x) ^ 2 - (16 / 3 : ℝ) * (Uminus x) ^ 3 -
      (8 / 3 : ℝ) * (Lminus x) ^ 3) μ)
    (c : ℝ)
    (hl10 : c ≤ ∫ x, 2 * (1 - Lplus x) ∂μ)
    (hl11 : c ≤ ∫ x, (4 * Uzero x - 2 * (Uzero x) ^ 2 - 2 * (Lzero x) ^ 2) ∂μ)
    (hl12 : c ≤ ∫ x, (8 * (Uminus x) ^ 2 - (16 / 3 : ℝ) * (Uminus x) ^ 3 -
      (8 / 3 : ℝ) * (Lminus x) ^ 3) ∂μ) :
    c ≤ 16 / 15 := by
  have h := integral_mono ((h10.const_mul 2).add (h11.const_mul 2) |>.add h12)
    (integrable_const (16 / 3 : ℝ))
    (fun x => pointwise_cap _ _ _ _ _ (horder x))
  simp only [Pi.add_apply] at h
  have he := integral_add ((h10.const_mul 2).add (h11.const_mul 2)) h12
  simp only [Pi.add_apply] at he
  rw [he, integral_add (h10.const_mul 2) (h11.const_mul 2)] at h
  simp only [integral_const_mul] at h hl10 hl11 hl12
  simp at h
  linarith

/-- A ratio that recovers the full binary bound from one top at cycle length five
would have to be at least 31/29, beyond the window cap. -/
theorem cycle_five_gap {c : ℝ} (hpos : 0 < c) (hc : c ≤ 16 / 15) :
    (31 : ℝ) * (1 + (1 - 1 / c) / 2) < 32 := by
  have hi : (15 / 16 : ℝ) ≤ 1 / c := by
    apply (le_div_iff₀ hpos).mpr
    linarith
  linarith

#print axioms averaged_type_cap
#print axioms cycle_five_gap

end WindowObstruction

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Lminus Uminus Lzero Uzero Lplus : Ω → ℝ)
    (horder : ∀ x, 0 ≤ Lminus x ∧ Lminus x ≤ Uminus x ∧ Uminus x ≤ Lzero x ∧
      Lzero x ≤ Uzero x ∧ Uzero x ≤ Lplus x ∧ Lplus x ≤ 1)
    (h10 : Integrable (fun x => 2 * (1 - Lplus x)) μ)
    (h11 : Integrable (fun x => 4 * Uzero x - 2 * (Uzero x) ^ 2 - 2 * (Lzero x) ^ 2) μ)
    (h12 : Integrable (fun x => 8 * (Uminus x) ^ 2 - (16 / 3 : ℝ) * (Uminus x) ^ 3 -
      (8 / 3 : ℝ) * (Lminus x) ^ 3) μ)
    (c : ℝ)
    (hl10 : c ≤ ∫ x, 2 * (1 - Lplus x) ∂μ)
    (hl11 : c ≤ ∫ x, (4 * Uzero x - 2 * (Uzero x) ^ 2 - 2 * (Lzero x) ^ 2) ∂μ)
    (hl12 : c ≤ ∫ x, (8 * (Uminus x) ^ 2 - (16 / 3 : ℝ) * (Uminus x) ^ 3 -
      (8 / 3 : ℝ) * (Lminus x) ^ 3) ∂μ) :
    c ≤ 16 / 15 := by
  exact WindowObstruction.averaged_type_cap μ Lminus Uminus Lzero Uzero Lplus horder h10 h11 h12 c hl10 hl11 hl12

#print axioms solution
