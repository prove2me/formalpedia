-- Prove2me | solution 1 for MixScale.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:04:31.184157+00:00
-- url     : https://prove2.me/submissions/1e7343fc-2783-471f-a1cc-959ea8390894

import Mathlib
import Definitions.hex_76.hex_69.Def_MixScale_Scalar

section
namespace MixScale.Dev.B1

lemma kernel_norm (z : ℝ) (hz : z ≠ 0) : ‖kernelK z‖ = 2 * |Real.sin (z / 2)| / |z| := by
  have hc : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hz) Complex.I_ne_zero
  have h1 : kernelK z = (Complex.exp ((z : ℂ) * Complex.I * (2 : ℝ)) -
      Complex.exp ((z : ℂ) * Complex.I * (1 : ℝ))) / ((z : ℂ) * Complex.I) := by
    unfold kernelK
    have : ∀ x : ℝ, Complex.exp (((z * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((z : ℂ) * Complex.I) * (x : ℂ)) := by
      intro x; congr 1; push_cast; ring
    simp_rw [this]
    rw [integral_exp_mul_complex hc]
  rw [h1, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : Complex.exp ((z : ℂ) * Complex.I * (2 : ℝ)) - Complex.exp ((z : ℂ) * Complex.I * (1 : ℝ))
      = Complex.exp (Complex.I * z) * (Complex.exp (Complex.I * z) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h2, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp


lemma kernel_zero : ‖kernelK 0‖ = 1 := by
  simp [kernelK]
  norm_num

lemma part1 (z : ℝ) : ‖kernelK z‖ ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; rw [kernel_zero]
  · rw [kernel_norm z hz]
    have hp : 0 < |z| := abs_pos.2 hz
    rw [div_le_one hp]
    have := Real.abs_sin_le_abs (x := z / 2)
    rw [abs_div, abs_two] at this
    linarith

lemma part2 (z : ℝ) (hz : z ≠ 0) : ‖kernelK z‖ ≤ 2 / |z| := by
  rw [kernel_norm z hz]
  have hp : 0 < |z| := abs_pos.2 hz
  exact div_le_div_of_nonneg_right (by nlinarith [Real.abs_sin_le_one (z / 2)]) hp.le

lemma part4 (z : ℝ) : 1 - z ^ 2 / 24 ≤ ‖kernelK z‖ := by
  by_cases hz : z = 0
  · subst hz; rw [kernel_zero]; norm_num
  · rw [kernel_norm z hz]
    have hp : 0 < |z| := abs_pos.2 hz
    have hs : |Real.sin (z / 2)| = |Real.sin (|z| / 2)| := by
      rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, neg_div, Real.sin_neg, abs_neg]
    have h3 := Real.sin_ge_sub_cube (x := |z| / 2) (by positivity)
    have h4 : Real.sin (|z| / 2) ≤ |Real.sin (|z| / 2)| := le_abs_self _
    rw [hs, le_div_iff₀ hp]
    have : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    nlinarith [sq_nonneg |z|]

lemma part3 : ∃ cK : ℝ, 0 < cK ∧ ∀ u z : ℝ, 0 < u → u ≤ 1 → u ≤ |z| → ‖kernelK z‖ ≤ 1 - cK * u ^ 2 := by
  refine ⟨1 / 40, by norm_num, ?_⟩
  intro u z hu hu1 huz
  have hz : z ≠ 0 := by
    intro h; rw [h] at huz; simp at huz; linarith
  have hp : 0 < |z| := abs_pos.2 hz
  rw [kernel_norm z hz]
  by_cases h4 : |z| ≤ 4
  · -- r ≤ cos (|z|/4)
    set x := |z| / 4 with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := by rw [hx]; linarith
    have hsin : |Real.sin (z / 2)| = |Real.sin (|z| / 2)| := by
      rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, neg_div, Real.sin_neg, abs_neg]
    have h2x : |z| / 2 = 2 * x := by rw [hx]; ring
    have hcos0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hsx : |Real.sin x| ≤ x := by
      have := Real.abs_sin_le_abs (x := x); rwa [abs_of_pos hx0] at this
    have hr : 2 * |Real.sin (z / 2)| / |z| ≤ Real.cos x := by
      rw [hsin, h2x, Real.sin_two_mul, div_le_iff₀ hp]
      have : |2 * Real.sin x * Real.cos x| = 2 * |Real.sin x| * Real.cos x := by
        rw [abs_mul, abs_mul, abs_of_nonneg hcos0, abs_two]
      rw [this]
      have : |z| = 4 * x := by rw [hx]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_right hsx hcos0]
    have hb := Real.cos_bound (x := x) (by rw [abs_of_pos hx0]; exact hx1)
    rw [abs_of_pos hx0] at hb
    have hx2 : x ^ 4 ≤ x ^ 2 := by
      have : x ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg x]
    have hcb : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by linarith [(abs_le.1 hb).2]
    have hux : u / 4 ≤ x := by rw [hx]; linarith
    have : u ^ 2 / 16 ≤ x ^ 2 := by nlinarith
    nlinarith
  · rw [not_le] at h4
    have : 2 * |Real.sin (z / 2)| / |z| ≤ 2 / |z| :=
      div_le_div_of_nonneg_right (by nlinarith [Real.abs_sin_le_one (z / 2)]) hp.le
    have h5 : 2 / |z| ≤ 1 / 2 := by rw [div_le_div_iff₀ hp (by norm_num)]; linarith
    nlinarith [sq_nonneg u]

end MixScale.Dev.B1

namespace MixScale
open Dev.B1

theorem chk_lemma_B_1 :
    (∀ z : ℝ, ‖kernelK z‖ ≤ 1) ∧ (∀ z : ℝ, z ≠ 0 → ‖kernelK z‖ ≤ 2 / |z|) ∧
    (∃ cK : ℝ, 0 < cK ∧ ∀ u z : ℝ, 0 < u → u ≤ 1 → u ≤ |z| → ‖kernelK z‖ ≤ 1 - cK * u ^ 2) ∧
    ∀ z : ℝ, 1 - z ^ 2 / 24 ≤ ‖kernelK z‖ :=
  ⟨part1, part2, part3, part4⟩

end MixScale
end

theorem solution : type_of% @MixScale.chk_lemma_B_1 := @MixScale.chk_lemma_B_1
