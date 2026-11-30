-- Prove2me | solution 1 for Set.Finite.iInf_mem_image
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:32:18.818083+00:00
-- url     : https://prove2.me/submissions/2ffff203-811b-4ef1-b407-00d758f1057e

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

set_option autoImplicit false

theorem solution (f : ι → α) {s : Set ι} (h : s.Nonempty) (hs : s.Finite) :
    ⨅ i ∈ s, f i ∈ f '' s := by
  have hne : hs.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simpa using hx⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image hs.toFinset f hne
  have hi' : i ∈ s := by simpa using hi
  have hmin' : ∀ b ∈ s, f i ≤ f b := by
    intro b hb
    exact hmin b (by simpa using hb)
  have hge : (⨅ j, ⨅ (_ : j ∈ s), f j) ≤ f i := (iInf_le _ i).trans (iInf_le _ hi')
  have hle : f i ≤ (⨅ j, ⨅ (_ : j ∈ s), f j) := by
    refine le_iInf (fun j => ?_)
    by_cases hj : j ∈ s
    · exact le_iInf (fun _ => hmin' j hj)
    · simp [hj]
  exact ⟨i, hi', (le_antisymm hge hle).symm⟩

