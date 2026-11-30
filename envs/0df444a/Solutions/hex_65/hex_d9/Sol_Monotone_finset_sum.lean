-- Prove2me | solution 1 for Monotone.finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:36:49.531078+00:00
-- url     : https://prove2.me/submissions/73ccd3b6-a395-42c5-90f3-481b69eb3aff

import Mathlib.LinearAlgebra.Dimension.Finite

set_option autoImplicit false


theorem solution {ι κ M : Type*} [Preorder ι] [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] {s : Finset κ} {f : κ → ι → M} (hf : ∀ k ∈ s, Monotone (f k)) :
    Monotone fun i ↦ ∑ k ∈ s, f k i := by
  exact Monotone.finsetSum hf

