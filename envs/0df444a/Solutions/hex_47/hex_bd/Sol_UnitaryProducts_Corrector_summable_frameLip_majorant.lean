-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_frameLip_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:08:53.802821+00:00
-- url     : https://prove2.me/submissions/e7579d5d-7325-4529-9082-24a0e288f2bf

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_82.hex_cf.Thm_UnitaryProducts_Corrector_summable_frameBound_majorant
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    Summable (fun n : ℕ ↦ frameCoeff n * n * r ^ (n - 1)) := by
  let R := (r + 2 * π) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 2 * π := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := hr0.trans hrR.le
  have hd (n : ℕ) (z : ℂ) : HasDerivAt (fun z : ℂ ↦ (frameCoeff n : ℂ) * z ^ n)
      ((frameCoeff n : ℂ) * n * z ^ (n - 1)) z := by
    exact ((hasDerivAt_pow n z).const_mul (frameCoeff n : ℂ)).congr_deriv (by ring)
  have hs := Complex.hasSum_deriv_of_summable_norm (summable_frameBound_majorant hR0 hR)
    (F := fun n z ↦ (frameCoeff n : ℂ) * z ^ n) (U := Metric.ball 0 R)
    (fun n z _ ↦ (hd n z).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball (fun n z hz ↦ ?_) (z := (r : ℂ)) ?_
  · have hs' := Complex.reCLM.summable hs.summable
    simpa only [(hd _ _).deriv, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, zero_mul, mul_zero,
      sub_zero, ← Complex.ofReal_pow] using hs'
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (frameCoeff_nonneg n), norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
      (mem_ball_zero_iff.mp hz).le n) (frameCoeff_nonneg n)
  · simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0] using hrR
end UnitaryProducts.Corrector
