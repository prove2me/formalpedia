-- Prove2me | solution 1 for isCompactSystem_singleton_empty
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:12:12.942022+00:00
-- url     : https://prove2.me/submissions/0645571d-f4ca-438e-a918-3cd2e39c52c4

import Mathlib

theorem solution {α : Type*} : IsCompactSystem {(∅ : Set α)} := by
  intro C hC hInter
  refine ⟨0, ?_⟩
  simp only [Set.mem_singleton_iff] at hC
  simp [Set.dissipate, hC 0]
