-- Prove2me | solution 1 for SYK.GaussianChaos.integrable_coord_mul_of_euclidean_expBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:48.154387+00:00
-- url     : https://prove2.me/submissions/d0784f2e-ac09-4e6f-ada1-6ff937599c98

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_b2.hex_c0.Thm_SYK_GaussianConcentration_integrable_abs_coord_mul_exp_c_sum_abs_pi

section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
/-- The bound for the Euclidean norm used for the disorder vector
in the manuscript. -/
private theorem euclidean_norm_le_sum_abs (g : ι → ℝ) :
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ ≤ ∑ j, |g j| := by
  classical
  have hsum : (WithLp.toLp 2 g : EuclideanSpace ℝ ι) =
      ∑ j, EuclideanSpace.single j (g j) := by
    ext i
    simp
  calc
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ =
        ‖∑ j, EuclideanSpace.single j (g j)‖ := congrArg norm hsum
    _ ≤ ∑ j, ‖EuclideanSpace.single j (g j)‖ := norm_sum_le _ _
    _ = ∑ j, |g j| := by simp
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution
    (h : (ι → ℝ) → ℝ) (hh : Continuous h) (i : ι)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hb : ∀ g, |h g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable (fun g => g i * h g)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hbase : Integrable
      (fun g : ι → ℝ => C * (|g i| * Real.exp (c * ∑ j, |g j|)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (SYK.GaussianConcentration.integrable_abs_coord_mul_exp_c_sum_abs_pi c i).const_mul C
  apply hbase.mono' ((continuous_apply i).mul hh).aestronglyMeasurable
  filter_upwards [] with g
  change |g i * h g| ≤ C * (|g i| * Real.exp (c * ∑ j, |g j|))
  rw [abs_mul]
  have hbound : |h g| ≤ C * Real.exp (c * ∑ j, |g j|) :=
    (hb g).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (euclidean_norm_le_sum_abs g) hc)) hC)
  calc
    |g i| * |h g| ≤ |g i| * (C * Real.exp (c * ∑ j, |g j|)) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = C * (|g i| * Real.exp (c * ∑ j, |g j|)) := by ring
end SYK.GaussianChaos
