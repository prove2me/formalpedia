-- Prove2me | solution 1 for enorm_sum_sq_of_pairwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:35.170069+00:00
-- url     : https://prove2.me/submissions/4962bd27-2224-4a06-9a22-6d8433871552

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, ∀ k ∈ s, f i ≠ 0 → f k ≠ 0 → i = k) :
    ‖∑ i ∈ s, f i‖ₑ ^ 2 = ∑ i ∈ s, ‖f i‖ₑ ^ 2 := by
  classical
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    have h1 : ∑ k ∈ s, f k = f i :=
      Finset.sum_eq_single_of_mem i hi fun k hk hki => by
        by_contra hne; exact hki (hf k hk i hi hne hfi)
    have h2 : ∑ k ∈ s, ‖f k‖ₑ ^ 2 = ‖f i‖ₑ ^ 2 :=
      Finset.sum_eq_single_of_mem i hi fun k hk hki => by
        by_contra hne
        have : f k ≠ 0 := by
          intro h0; apply hne; simp [h0]
        exact hki (hf k hk i hi this hfi)
    rw [h1, h2]
  · push_neg at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun i hi => by simp [h i hi]]
    simp
