-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_sum_range_odd_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:26:41.141858+00:00
-- url     : https://prove2.me/submissions/f4c526e6-fd65-45ed-865f-9fa45d311cb8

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
theorem _root_.solution (q : ℕ) (A B C : ℕ → ℝ)
    (hzero : B 0 = A 0)
    (hinner : ∀ j : ℕ, j < q → B (j + 1) = A (j + 1) + C j)
    (htop : C q = 0) :
    ∑ l ∈ Finset.range (q + 1), B l =
      (∑ j ∈ Finset.range (q + 1), A j) + ∑ j ∈ Finset.range (q + 1), C j := by
  rw [Finset.sum_range_succ' B q, Finset.sum_range_succ' A q,
    Finset.sum_range_succ C q, htop, hzero]
  have hsum : ∑ j ∈ Finset.range q, B (j + 1) =
      ∑ j ∈ Finset.range q, (A (j + 1) + C j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hinner j (Finset.mem_range.mp hj)
  rw [hsum, Finset.sum_add_distrib]
  ring
end Auto
