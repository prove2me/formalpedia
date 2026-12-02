-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.imageUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:20:23.210834+00:00
-- url     : https://prove2.me/submissions/36e39d51-49d3-4232-8619-064f513877f3

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (s t : Set α) :
    f '' (s ∪ t) = f '' s ∪ f '' t := by
  simp [Set.image_union]
