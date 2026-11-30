-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_sum_range_even_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:26:51.853593+00:00
-- url     : https://prove2.me/submissions/b5720277-b4cd-4e14-9d18-6976f2b27ac2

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
    (hinner : ∀ j, j < q → B (j + 1) = A (j + 1) + C j)
    (htop : B (q + 1) = C q) :
    ∑ l ∈ Finset.range (q + 2), B l =
      (∑ j ∈ Finset.range (q + 1), A j) + ∑ j ∈ Finset.range (q + 1), C j := by
  rw [show q + 2 = (q + 1) + 1 by omega, Finset.sum_range_succ' B (q + 1)]
  rw [Finset.sum_range_succ (fun j => B (j + 1)) q,
    Finset.sum_range_succ' A q, Finset.sum_range_succ C q, htop, hzero]
  have hsum : ∑ x ∈ Finset.range q, B (x + 1) =
      ∑ x ∈ Finset.range q, (A (x + 1) + C x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hinner x (Finset.mem_range.mp hx)
  rw [hsum, Finset.sum_add_distrib]
  ring
end Auto
