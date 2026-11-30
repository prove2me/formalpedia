-- Prove2me | solution 1 for Kyprianou.Ch06.finiteIncrementBlockReconstruction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:32:56.9692+00:00
-- url     : https://prove2.me/submissions/0cc17289-c1a4-4fc7-96e3-cdf89131ec12

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Intervals
open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false

/-- Finite increment blocks determine every relative path value by telescoping. -/
theorem solution (k l : Nat) :
    ∃ F : (Fin l → Real) → Nat → Real,
      (∀ j, Measurable (fun v => F v j)) ∧
      (∀ S : Nat → Real, ∀ j ≤ l,
        F (fun i : Fin l => S (k+i.val+1)-S (k+i.val)) j = S (k+j)-S k) := by
  let F : (Fin l → Real) → Nat → Real := fun v j =>
    ∑ i ∈ Finset.range j, if h : i < l then v ⟨i,h⟩ else 0
  refine ⟨F, ?_, ?_⟩
  · intro j
    apply Finset.measurable_sum
    intro i hi
    by_cases h : i < l
    · simpa [h] using (measurable_pi_apply (⟨i,h⟩ : Fin l))
    · simp [h]
  · intro S j hj
    change (∑ i ∈ Finset.range j, if h : i < l then
      S (k+i+1)-S (k+i) else 0) = _
    have he : (∑ i ∈ Finset.range j, if h : i < l then
        S (k+i+1)-S (k+i) else 0) =
        ∑ i ∈ Finset.range j, (S (k+i+1)-S (k+i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [dif_pos (lt_of_lt_of_le hi hj)]
    rw [he]
    exact Finset.sum_range_sub (fun i => S (k+i)) j
