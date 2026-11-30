-- Prove2me | solution 1 for TDudley.finite_sup_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:37:57.770887+00:00
-- url     : https://prove2.me/submissions/7e270a4c-af14-47d7-b810-62c6582a43b2

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*}
  {A : Set α} (hA : A.Finite)
  (X : α → ℝ)
  (u v : α) (hu : u ∈ A) (hv : v ∈ A) :
  |X u - X v| ≤ ⨆ x ∈ A, ⨆ y ∈ A, |X x - X y| := by
    have h_finset : ∀ x ∈ A, ∀ y ∈ A, |X x - X y| ≤ ⨆ x ∈ A, ⨆ y ∈ A, |X x - X y| := by
      refine' fun x hx y hy => le_trans _ ( le_ciSup _ x );
      · exact
          le_trans
            (le_trans
              (le_ciSup ⟨|X x - X y|, Set.forall_mem_range.2 fun _ => le_rfl⟩ hy)
              (le_ciSup
                (show BddAbove ( Set.range fun y => ⨆ ( hy : y ∈ A ), |X x - X y| ) from
                  ⟨ ∑ i ∈ hA.toFinset, |X x - X i|,
                    Set.forall_mem_range.2 fun y => by
                      rw [ciSup_eq_ite]
                      split_ifs with hy'
                      · exact Finset.single_le_sum (fun i _ => abs_nonneg (X x - X i)) (hA.mem_toFinset.mpr hy')
                      · exact le_trans (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg (X x - X i)) ⟩)
                y))
            (le_ciSup ⟨⨆ y ∈ A, |X x - X y|, Set.forall_mem_range.2 fun _ => le_rfl⟩ hx)
      · 
        have h_finite_range : Set.Finite (Set.range (fun x : α => ⨆ (hx : x ∈ A), ⨆ y ∈ A, |X x - X y|)) := by
          
          have h_finite_range : Set.Finite (Set.image (fun x => ⨆ (hx : x ∈ A), ⨆ y ∈ A, |X x - X y|) A) := by
            exact hA.image _;
          exact Set.Finite.subset ( h_finite_range.union ( Set.finite_singleton 0 ) ) ( Set.range_subset_iff.2 fun x => if hx : x ∈ A then Or.inl ⟨ x, hx, rfl ⟩ else Or.inr <| by simp [hx] );
        exact h_finite_range.bddAbove;
    exact h_finset u hu v hv
end TDudley
