-- Prove2me | solution 1 for SYK.GaussianConcentration.standardGaussianMeasureOnEuclidean_integral_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:34.870927+00:00
-- url     : https://prove2.me/submissions/dfaa1d12-a565-487f-99af-a152e54a9828

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] :
    (standardGaussianMeasureOnEuclidean ι)[id] = (0 : EuclideanSpace ℝ ι) := by
  rw [standardGaussianMeasureOnEuclidean, map_pi_eq_stdGaussian]
  exact integral_id_stdGaussian
end SYK.GaussianConcentration
