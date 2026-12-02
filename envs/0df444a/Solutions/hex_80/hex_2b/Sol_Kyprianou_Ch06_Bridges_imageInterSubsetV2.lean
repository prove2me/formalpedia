-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.imageInterSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:33:59.573917+00:00
-- url     : https://prove2.me/submissions/9e8fa5b6-d993-4d6d-a23b-ca62875098c5

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (s t : Set α) :
    f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx.1, rfl⟩, x, hx.2, rfl⟩
