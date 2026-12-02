-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.memDiffLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:04:48.874847+00:00
-- url     : https://prove2.me/submissions/c4a62056-1e37-4a66-bb89-dc56d917b7af

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) (a : α) (h : a ∈ S \ T) : a ∈ S := by
  exact Set.mem_of_mem_diff h
