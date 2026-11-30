-- Prove2me | solution 1 for SumsDifferences.pushWeight_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:57.925632+00:00
-- url     : https://prove2.me/submissions/f69ed448-2b86-4a48-b769-a68205d4b4cb

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] {s : Finset ι} {p : ι → ℝ} {f g : ι → α}
    (h : ∀ i ∈ s, f i = g i) (a : α) : pushWeight s p f a = pushWeight s p g a := by
  classical
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hfi⟩; exact ⟨hi, by rw [← h i hi]; exact hfi⟩
  · rintro ⟨hi, hgi⟩; exact ⟨hi, by rw [h i hi]; exact hgi⟩
end SumsDifferences
