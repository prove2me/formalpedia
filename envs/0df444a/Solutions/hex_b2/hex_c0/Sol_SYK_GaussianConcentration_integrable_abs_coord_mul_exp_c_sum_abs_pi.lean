-- Prove2me | solution 1 for SYK.GaussianConcentration.integrable_abs_coord_mul_exp_c_sum_abs_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:59:39.338431+00:00
-- url     : https://prove2.me/submissions/f2fc5b4c-d874-4540-8aa8-02751b6bf53a

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Theorems.hex_1b.hex_7d.Thm_SYK_GaussianConcentration_integrable_exp_c_sum_abs_pi

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι]
    (c : ℝ) (i : ι) :
    Integrable (fun y : ι → ℝ => |y i| * Real.exp (c * ∑ j, |y j|))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  refine (integrable_exp_c_sum_abs_pi (|c| + 1)).mono' (by fun_prop) ?_
  filter_upwards [] with y
  rw [Real.norm_of_nonneg (by positivity)]
  have hsum : |y i| ≤ ∑ j, |y j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
  have hsum_nonneg : 0 ≤ ∑ j, |y j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg (y j))
  calc
    |y i| * Real.exp (c * ∑ j, |y j|) ≤
        Real.exp |y i| * Real.exp (c * ∑ j, |y j|) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |y i|])
        (Real.exp_nonneg _)
    _ = Real.exp (|y i| + c * ∑ j, |y j|) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((|c| + 1) * ∑ j, |y j|) := by
      apply Real.exp_le_exp.mpr
      have hc := mul_le_mul_of_nonneg_right (le_abs_self c) hsum_nonneg
      nlinarith
end SYK.GaussianConcentration
