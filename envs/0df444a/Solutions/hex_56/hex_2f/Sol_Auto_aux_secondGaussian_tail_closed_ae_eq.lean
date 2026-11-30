-- Prove2me | solution 1 for Auto.aux_secondGaussian_tail_closed_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:02:47.506585+00:00
-- url     : https://prove2.me/submissions/b66a0f78-25c4-4c15-a708-5b45bd6194a1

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
theorem _root_.solution :
    (fun x : ℝ => if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) =ᵐ[volume]
      fun x : ℝ => if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0 := by
  change ∀ᵐ x : ℝ ∂volume,
    (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) =
      (if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0)
  rw [ae_iff]
  apply MeasureTheory.measure_mono_null
  · intro x hx
    have hxeq : |x| = (1 / 2 : ℝ) := by
      by_contra hne
      apply hx
      by_cases hclosed : (1 / 2 : ℝ) ≤ |x|
      · have hopen : (1 / 2 : ℝ) < |x| :=
          lt_of_le_of_ne hclosed (fun h => hne h.symm)
        rw [if_pos hclosed, if_pos hopen]
      · have hopen : ¬ (1 / 2 : ℝ) < |x| := not_lt.mpr (le_of_not_ge hclosed)
        rw [if_neg hclosed, if_neg hopen]
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hxeq
  · have hnull : volume ({(1 / 2 : ℝ)} ∪ {-(1 / 2 : ℝ)}) = 0 :=
      MeasureTheory.measure_union_null (measure_singleton _) (measure_singleton _)
    simpa only [Set.singleton_union] using hnull
end Auto
