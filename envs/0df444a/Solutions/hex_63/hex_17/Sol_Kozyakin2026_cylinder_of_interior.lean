-- Prove2me | solution 1 for Kozyakin2026.cylinder_of_interior
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:29:40.894562+00:00
-- url     : https://prove2.me/submissions/11bc646b-5d9c-4d1f-912f-24074fb8143e

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib
open Kozyakin2026

theorem solution {α : Type*} [TopologicalSpace α] (S : Set (ℕ → α))
    (hS : (interior S).Nonempty) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ x : ℕ → α, ∀ a : ℕ → α, (∀ i < k, a i = x i) → a ∈ S := by
  obtain ⟨f, hf⟩ := hS
  obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.1 isOpen_interior) f hf
  refine ⟨I.sup id + 1, Nat.le_add_left 1 _, f, fun a ha => interior_subset (hsub ?_)⟩
  intro i hi
  have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [ha i (Nat.lt_succ_of_le hle)]
  exact (hu i hi).2


