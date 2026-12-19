-- Prove2me | solution 1 for DerivativeChainShadow.forward_half_slope_interval_length
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:42:20.140687+00:00
-- url     : https://prove2.me/submissions/40e8a463-4d2f-47b1-8995-03cc168c9ef3

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators
namespace SprintForwardHelpers
theorem forward_half_slope_moments (v : ℂ) (hf : 0 ≤ v.re) :
    (‖v‖ + v.re) * (v.im / (‖v‖ + v.re)) = v.im ∧
      (‖v‖ + v.re) * (v.im / (‖v‖ + v.re))^2 = ‖v‖ - v.re := by
  by_cases hv : v = 0
  · simp [hv]
  have hw : ‖v‖ + v.re ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hv) hf)
  have hn : ‖v‖^2 = v.re^2 + v.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  constructor
  · field_simp
  · have hy : v.im^2 = (‖v‖ - v.re) * (‖v‖ + v.re) := by nlinarith
    calc
      (‖v‖ + v.re) * (v.im / (‖v‖ + v.re))^2 = v.im^2 / (‖v‖ + v.re) := by
        field_simp
      _ = ‖v‖ - v.re := (div_eq_iff hw).mpr hy

theorem forward_half_slope_interval_edge (v : ℂ) (a b : ℝ) (hf : 0 ≤ v.re)
    (ha : a ≤ v.im / (‖v‖ + v.re)) (hb : v.im / (‖v‖ + v.re) ≤ b) :
    ‖v‖ - v.re ≤ (a + b) * v.im - a * b * (‖v‖ + v.re) := by
  have hw : 0 ≤ ‖v‖ + v.re := add_nonneg (norm_nonneg v) hf
  have hp := mul_nonneg hw (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  obtain ⟨h₁, h₂⟩ := forward_half_slope_moments v hf
  have he : (‖v‖ + v.re) *
      ((v.im / (‖v‖ + v.re) - a) * (b - v.im / (‖v‖ + v.re))) =
      (a + b) * v.im - a * b * (‖v‖ + v.re) - (‖v‖ - v.re) := by
    calc
      _ = (a + b) * ((‖v‖ + v.re) * (v.im / (‖v‖ + v.re))) -
          a * b * (‖v‖ + v.re) - (‖v‖ + v.re) * (v.im / (‖v‖ + v.re))^2 := by ring
      _ = _ := by rw [h₁, h₂]
  linarith

private theorem half_angle_quadratic_bound (L X Y D a b : ℝ)
    (hL : 0 ≤ L) (hX : 0 ≤ X) (hD : 0 ≤ D) (hXD : X ≤ D)
    (hDsq : D^2 = X^2 + Y^2)
    (hi : L - X ≤ (a + b) * Y - a * b * (L + X))
    (hab : a ≤ b) (hw : b - a < 2) :
    L ≤ ((1 + (b - a)^2 / 4) / (1 - (b - a)^2 / 4)) * D := by
  let A : ℝ := (b - a)^2 / 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA1 : A < 1 := by
    dsimp [A]
    have hs := mul_self_lt_mul_self (sub_nonneg.mpr hab) hw
    nlinarith
  have hW : 0 ≤ L + X := add_nonneg hL hX
  have hm := mul_nonneg hW (sub_nonneg.mpr hi)
  have hs := sq_nonneg (Y - (a + b) * (L + X) / 2)
  have hcore : L^2 - D^2 ≤ A * (L + X)^2 := by
    dsimp [A]
    nlinarith only [hm, hs, hDsq]
  have hmono : (L + X)^2 ≤ (L + D)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hXD) (by linarith : 0 ≤ 2 * L + D + X)
    nlinarith
  have hfinal := hcore.trans (mul_le_mul_of_nonneg_left hmono hA)
  change L ≤ ((1 + A) / (1 - A)) * D
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith : 0 < 1 - A)).mpr
  by_cases hz : L + D = 0
  · have hL0 : L = 0 := by linarith
    have hD0 : D = 0 := by linarith
    simp [hL0, hD0]
  · have hp : 0 < L + D := lt_of_le_of_ne (add_nonneg hL hD) (Ne.symm hz)
    by_contra hbad
    have hbad' : 0 < (1 - A) * L - (1 + A) * D := by linarith
    have hprod := mul_pos hbad' hp
    nlinarith only [hfinal, hprod]
end SprintForwardHelpers
open SprintForwardHelpers
theorem solution {n : ℕ} (v : Fin n → ℂ) (a b : ℝ)
    (hf : ∀ i, 0 ≤ (v i).re)
    (ha : ∀ i, v i ≠ 0 → a ≤ (v i).im / (‖v i‖ + (v i).re))
    (hb : ∀ i, v i ≠ 0 → (v i).im / (‖v i‖ + (v i).re) ≤ b)
    (hab : a ≤ b) (hw : b - a < 2) :
    (∑ i, ‖v i‖) ≤ ((1 + (b - a)^2 / 4) / (1 - (b - a)^2 / 4)) * ‖∑ i, v i‖ := by
  have hedge (i : Fin n) : ‖v i‖ - (v i).re ≤
      (a + b) * (v i).im - a * b * (‖v i‖ + (v i).re) := by
    by_cases hz : v i = 0
    · simp [hz]
    exact forward_half_slope_interval_edge (v i) a b (hf i) (ha i hz) (hb i hz)
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hedge i)
  have hi' : (∑ i, ‖v i‖) - (∑ i, (v i).re) ≤
      (a + b) * (∑ i, (v i).im) - a * b * ((∑ i, ‖v i‖) + ∑ i, (v i).re) := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hi
  have hDsq : ‖∑ i, v i‖^2 = (∑ i, (v i).re)^2 + (∑ i, (v i).im)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.re_sum, Complex.im_sum, pow_two]
  have hXD : (∑ i, (v i).re) ≤ ‖∑ i, v i‖ := by
    simpa only [Complex.re_sum] using Complex.re_le_norm (∑ i, v i)
  exact half_angle_quadratic_bound _ _ _ _ a b
    (Finset.sum_nonneg (fun i _ => norm_nonneg (v i)))
    (Finset.sum_nonneg (fun i _ => hf i)) (norm_nonneg _) hXD hDsq hi' hab hw
