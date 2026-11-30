-- Prove2me | solution 1 for Auto.aux_faaDiBruno_ordered_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:34.709737+00:00
-- url     : https://prove2.me/submissions/d98a9e7c-5988-4f1d-96a6-d23a1e839704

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
theorem _root_.solution
    (N : ℕ) (f g : ℝ → ℝ) (x : ℝ)
    (hg : ContDiffAt ℝ N g (f x)) (hf : ContDiffAt ℝ N f x)
    (A B : ℕ → ℝ)
    (hA : ∀ m : ℕ, m ≤ N → |iteratedDeriv m g (f x)| ≤ A m)
    (hB : ∀ m : ℕ, m ≤ N → |iteratedDeriv m f x| ≤ B m) :
    |iteratedDeriv N (g ∘ f) x| ≤
      ∑ c : OrderedFinpartition N, A c.length * ∏ j, B (c.partSize j) := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hg hf le_rfl]
  calc
    |∑ c : OrderedFinpartition N,
        iteratedDeriv c.length g (f x) * ∏ j, iteratedDeriv (c.partSize j) f x| ≤
        ∑ c : OrderedFinpartition N,
          |iteratedDeriv c.length g (f x) * ∏ j, iteratedDeriv (c.partSize j) f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : OrderedFinpartition N, A c.length * ∏ j, B (c.partSize j) := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul, Finset.abs_prod]
      have hAc : 0 ≤ A c.length :=
        (abs_nonneg (iteratedDeriv c.length g (f x))).trans (hA c.length c.length_le)
      apply mul_le_mul (hA c.length c.length_le)
      · apply Finset.prod_le_prod
        · intro j _
          exact abs_nonneg (iteratedDeriv (c.partSize j) f x)
        · intro j _
          exact hB (c.partSize j) (c.partSize_le j)
      · exact Finset.prod_nonneg fun j _ =>
          abs_nonneg (iteratedDeriv (c.partSize j) f x)
      · exact hAc
end Auto
