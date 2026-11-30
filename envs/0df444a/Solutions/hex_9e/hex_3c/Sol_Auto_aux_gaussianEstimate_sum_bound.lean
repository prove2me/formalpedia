-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:02.706384+00:00
-- url     : https://prove2.me/submissions/7ee705c8-f399-40f4-92a1-868f70b14063

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_ec.hex_3b.Thm_Auto_aux_gaussianEstimate_term_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1),
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
        (2 : ℝ) ^ (n - 2 * k) * Real.pi ^ (n - k) ≤
      ((n / 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n ^ 2 + 3 * n) := by
  simpa [Finset.card_range, nsmul_eq_mul] using
    (Finset.sum_le_card_nsmul (Finset.range (n / 2 + 1))
      (fun k => (n.factorial : ℝ) /
        ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
          (2 : ℝ) ^ (n - 2 * k) * Real.pi ^ (n - k))
      ((2 : ℝ) ^ (n ^ 2 + 3 * n)) (by
        intro k _
        exact aux_gaussianEstimate_term_bound n k))
end Auto
