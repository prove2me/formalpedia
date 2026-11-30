-- Prove2me | solution 1 for Auto.aux_squareRootGaussianDifference_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:14:54.520613+00:00
-- url     : https://prove2.me/submissions/bcbe5aa1-a15c-4b82-8794-179e9ede9afe

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_ec.hex_0b.Thm_Auto_aux_diagonalSquareRootFrequency_nonneg
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
public import Theorems.hex_9c.hex_13.Thm_Auto_gaussian_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) :
    Integrable (fun ξ : ℝ =>
      Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ))) := by
  have ht₀ : 0 < a (j - 1) := (ha (j - 1)).1
  have hscale : 2 * a (j - 1) ≤ a j := by
    convert (ha (j - 1)).2 using 1; ring_nf
  have hrad (ξ : ℝ) :
      0 ≤ Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ) :=
    aux_diagonalSquareRootFrequency_nonneg (by nlinarith) hscale ξ
  have hcontinuous : Continuous (fun ξ : ℝ =>
      Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ))) := by
    apply Continuous.sqrt
    exact (gaussian_continuous.comp
      (continuous_const.mul continuous_id)).sub
      (gaussian_continuous.comp (continuous_const.mul continuous_id))
  have hcoefficient : 0 < Real.pi * a (j - 1) ^ 2 / 2 := by
    positivity
  have hmajorant : Integrable (fun ξ : ℝ =>
      Real.exp (-(Real.pi * a (j - 1) ^ 2 / 2) * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq hcoefficient
  refine hmajorant.mono' hcontinuous.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ)) ≤
        Real.sqrt (Auto.gaussian (a (j - 1) * ξ)) :=
      Real.sqrt_le_sqrt (sub_le_self _ (aux_gaussian_pos _).le)
    _ = Real.exp (-Real.pi * (a (j - 1) * ξ) ^ 2 / 2) := by
      change Real.sqrt (Real.exp (-Real.pi * (a (j - 1) * ξ) ^ 2)) = _
      rw [← Real.exp_half]
    _ = Real.exp (-(Real.pi * a (j - 1) ^ 2 / 2) * ξ ^ 2) := by
      congr 1
      ring
end Auto
