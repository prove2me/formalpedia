-- Prove2me | solution 1 for SumsDifferences.pushWeight_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:28.713361+00:00
-- url     : https://prove2.me/submissions/935f1e8c-9530-45d6-808c-2640b936d27f

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution (s : Finset ι) (p : ι → ℝ) (f : ι → α) (ψ : α → γ) (c : γ) :
    pushWeight (s.image f) (pushWeight s p f) ψ c = pushWeight s p (fun i => ψ (f i)) c := by
  classical
  simp only [pushWeight]
  have h1 : ∀ a ∈ (s.image f).filter (fun a => ψ a = c),
      ∑ i ∈ s with f i = a, p i
        = ∑ i ∈ (s.filter (fun i => ψ (f i) = c)) with f i = a, p i := by
    intro a ha
    simp only [Finset.mem_filter] at ha
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, rfl⟩; exact ⟨⟨hi, ha.2⟩, rfl⟩
    · rintro ⟨⟨hi, _⟩, rfl⟩; exact ⟨hi, rfl⟩
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_fiberwise_of_maps_to (fun i hi => ?_) p
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_image_of_mem f hi.1, hi.2⟩
end SumsDifferences
