-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_polynomial_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:49:57.365743+00:00
-- url     : https://prove2.me/submissions/300b48f6-e4d3-4f17-b761-52fb4510b4ef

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
theorem _root_.solution (n : ℕ) (x : ℝ) :
    deriv (aux_gaussianEstimate_polynomial n) x =
      ∑ l ∈ Finset.range (n / 2 + 1),
        aux_gaussianEstimate_coeff n l * ((n - 2 * l : ℕ) : ℝ) *
          x ^ (n - 2 * l - 1) := by
  unfold aux_gaussianEstimate_polynomial
  let s := Finset.range (n / 2 + 1)
  have h' : HasDerivAt
      (∑ l ∈ s, fun y : ℝ => aux_gaussianEstimate_coeff n l * y ^ (n - 2 * l))
      (∑ l ∈ s, aux_gaussianEstimate_coeff n l * ((n - 2 * l : ℕ) : ℝ) *
        x ^ (n - 2 * l - 1)) x := by
    apply HasDerivAt.sum
    intro l _
    simpa [mul_assoc] using
      ((hasDerivAt_id x).pow (n - 2 * l)).const_mul (aux_gaussianEstimate_coeff n l)
  exact h'.deriv
end Auto
