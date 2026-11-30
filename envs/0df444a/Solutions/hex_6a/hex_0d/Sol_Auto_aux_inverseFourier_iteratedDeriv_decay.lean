-- Prove2me | solution 1 for Auto.aux_inverseFourier_iteratedDeriv_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:30.305247+00:00
-- url     : https://prove2.me/submissions/64ad9143-95e5-43bb-b4bf-7cdfcb275a13

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_95.hex_95.Thm_Auto_aux_norm_inverseFourier_le_integral_norm
public import Theorems.hex_75.hex_ee.Thm_Auto_aux_inverseFourier_iteratedDeriv
public import Theorems.hex_39.hex_1c.Thm_Auto_aux_norm_fourier_derivative_factor


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ n zeta)
    (hzetaInt : ∀ k : ℕ, k ≤ n → Integrable (iteratedDeriv k zeta))
    (x : ℝ) (hx : x ≠ 0) :
    ‖FourierTransformInv.fourierInv zeta x‖ ≤
      (2 * Real.pi)⁻¹ ^ n * |x|⁻¹ ^ n * ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖ := by
  have hid := aux_inverseFourier_iteratedDeriv n zeta hzeta hzetaInt x
  have hfactorNorm :
      ‖FourierTransformInv.fourierInv (iteratedDeriv n zeta) x‖ =
        (2 * Real.pi * |x|) ^ n * ‖FourierTransformInv.fourierInv zeta x‖ := by
    rw [hid, norm_mul, norm_pow, aux_norm_fourier_derivative_factor]
  have hbound := aux_norm_inverseFourier_le_integral_norm (iteratedDeriv n zeta) x
  have habspos : 0 < |x| := abs_pos.mpr hx
  have hfactorpos : 0 < (2 * Real.pi * |x|) ^ n :=
    pow_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) habspos) _
  apply le_of_mul_le_mul_left ?_ hfactorpos
  calc
    (2 * Real.pi * |x|) ^ n * ‖FourierTransformInv.fourierInv zeta x‖ =
        ‖FourierTransformInv.fourierInv (iteratedDeriv n zeta) x‖ := hfactorNorm.symm
    _ ≤ ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖ := hbound
    _ = (2 * Real.pi * |x|) ^ n *
        ((2 * Real.pi)⁻¹ ^ n * |x|⁻¹ ^ n * ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖) := by
      have hpi : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
      have habs : |x| ≠ 0 := ne_of_gt habspos
      have hscale : (2 * Real.pi * |x|) ^ n *
          ((2 * Real.pi)⁻¹ ^ n * |x|⁻¹ ^ n) = 1 := by
        rw [show 2 * Real.pi * |x| = (2 * Real.pi) * |x| by ring, mul_pow,
          inv_pow, inv_pow]
        field_simp
      calc
        ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖ =
            1 * ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖ := by ring
        _ = ((2 * Real.pi * |x|) ^ n *
            ((2 * Real.pi)⁻¹ ^ n * |x|⁻¹ ^ n)) *
            ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖ := by rw [hscale]
        _ = (2 * Real.pi * |x|) ^ n *
            ((2 * Real.pi)⁻¹ ^ n * |x|⁻¹ ^ n *
              ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖) := by ring
end Auto
