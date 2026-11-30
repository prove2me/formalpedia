-- Prove2me | solution 1 for Auto.aux_norm_le_two_mul_add_mul_inv_one_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:58.494373+00:00
-- url     : https://prove2.me/submissions/95415bbb-5e52-49dc-a095-66f928679aae

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {f : ℝ → ℂ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (huniform : ∀ x : ℝ, ‖f x‖ ≤ a)
    (hdecay : ∀ x : ℝ, x ≠ 0 → ‖f x‖ ≤ b * |x|⁻¹ ^ 2) (x : ℝ) :
    ‖f x‖ ≤ 2 * (a + b) * (1 + x ^ 2)⁻¹ := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  by_cases hx : |x| ≤ 1
  · have hxsq : x ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        (sq_le_sq₀ (abs_nonneg x) zero_le_one).mpr hx
    calc
      ‖f x‖ ≤ a := huniform x
      _ ≤ 2 * (a + b) * (1 + x ^ 2)⁻¹ := by
        rw [show 2 * (a + b) * (1 + x ^ 2)⁻¹ =
          (2 * (a + b)) / (1 + x ^ 2) by field_simp]
        apply (le_div_iff₀ hden).2
        have hmul : a * (1 + x ^ 2) ≤ a * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) ha
        nlinarith
  · have hxone : 1 < |x| := lt_of_not_ge hx
    have hxne : x ≠ 0 := by
      intro hzero
      subst x
      norm_num at hxone
    have habspos : 0 < |x| := abs_pos.mpr hxne
    have habssq : 1 ≤ |x| ^ 2 := by
      simpa only [one_pow] using
        (sq_le_sq₀ zero_le_one (by positivity)).mpr (le_of_lt hxone)
    have hinv : |x|⁻¹ ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [show |x|⁻¹ ^ 2 = 1 / |x| ^ 2 by field_simp,
        show 2 * (1 + x ^ 2)⁻¹ = 2 / (1 + x ^ 2) by field_simp]
      apply (div_le_div_iff₀ (sq_pos_of_pos habspos) hden).2
      rw [sq_abs] at habssq ⊢
      nlinarith
    calc
      ‖f x‖ ≤ b * |x|⁻¹ ^ 2 := hdecay x hxne
      _ ≤ b * (2 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hb
      _ ≤ 2 * (a + b) * (1 + x ^ 2)⁻¹ := by
        have hinv_nonneg : 0 ≤ (1 + x ^ 2)⁻¹ := inv_nonneg.mpr hden.le
        calc
          b * (2 * (1 + x ^ 2)⁻¹) = (2 * b) * (1 + x ^ 2)⁻¹ := by ring
          _ ≤ (2 * (a + b)) * (1 + x ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) hinv_nonneg
end Auto
