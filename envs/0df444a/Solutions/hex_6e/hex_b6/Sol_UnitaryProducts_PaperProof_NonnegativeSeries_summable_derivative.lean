-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.summable_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:21:38.729251+00:00
-- url     : https://prove2.me/submissions/eb4f89d5-eef4-4a61-95e1-b139f83dce66

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    Summable (fun n ↦ c n * n * r ^ (n - 1)) := by
  let R := (r + 2 * π) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 2 * π := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := hr0.trans hrR.le
  have hd (n : ℕ) (z : ℂ) : HasDerivAt (fun z : ℂ ↦ (c n : ℂ) * z ^ n)
      ((c n : ℂ) * n * z ^ (n - 1)) z := by
    refine (((hasDerivAt_id z).pow n).const_mul (c n : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp [mul_assoc]
  have hs := Complex.hasSum_deriv_of_summable_norm (hc.converges R hR0 hR)
    (F := fun n z ↦ (c n : ℂ) * z ^ n) (U := Metric.ball 0 R)
    (fun n z _ ↦ (hd n z).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball (fun n z hz ↦ ?_) (z := (r : ℂ)) ?_
  · have hs' := Complex.reCLM.summable hs.summable
    simpa only [(hd _ _).deriv, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.natCast_re,
      Complex.ofReal_im, Complex.natCast_im, zero_mul, mul_zero, sub_zero,
      ← Complex.ofReal_pow] using hs'
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n), norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
      (mem_ball_zero_iff.mp hz).le n) (hc.nonneg n)
  · simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      using hrR
end NonnegativeSeries
end UnitaryProducts.PaperProof
