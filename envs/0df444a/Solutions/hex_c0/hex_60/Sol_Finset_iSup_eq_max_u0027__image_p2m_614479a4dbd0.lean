-- Prove2me | solution 1 for Finset.iSup_eq_max_u0027__image_p2m_614479a4dbd0
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:16:36.688057+00:00
-- url     : https://prove2.me/submissions/d0d80bb9-3334-406a-952c-2eb968848359

import Mathlib

variable {α ι : Type*} [CompleteLinearOrder α]

set_option autoImplicit false

theorem solution (f : ι → α) {s : Finset ι} (h : s.Nonempty)
    (h' : (s.image f).Nonempty := by simpa using h) :
    ⨆ i ∈ s, f i = (s.image f).max' h' := by
  apply le_antisymm
  · refine iSup_le (fun i => iSup_le (fun hi => ?_))
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp (Finset.max'_mem (s.image f) h')
    rw [← hfi]
    exact le_iSup_of_le i (le_iSup_of_le hi (le_refl _))
