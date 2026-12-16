-- Prove2me | solution 1 for Sublemma.MO.mo_249345_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:26.957102+00:00
-- url     : https://prove2.me/submissions/6e70f132-fb5e-41b0-b2d6-aefb494acc38

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Definitions.hex_83.hex_9f.Def_Sublemma_Defs_mo_249345

set_option autoImplicit false

open Sublemma.Defs.mo_249345

private theorem tuple (σ : Fin 6 → Fin 3) : σ = ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] := by
  funext i
  fin_cases i <;> rfl

private theorem lower : ∀ a b c d e f : Fin 3, 18 ≤ makespan ![a, b, c, d, e, f] := by
  decide +kernel

private theorem sumsq_lower : ∀ a b c d e f : Fin 3, 811 ≤ sumsq ![a, b, c, d, e, f] := by
  decide +kernel

private theorem ties : ∀ a b c d e f : Fin 3,
    sumsq ![a, b, c, d, e, f] = 811 → makespan ![a, b, c, d, e, f] ≤ 19 := by
  decide +kernel

theorem solution : (∃ σ, makespan σ = 18) ∧ (∀ σ, 18 ≤ makespan σ) ∧
    ∃ σ, (∀ τ, sumsq σ ≤ sumsq τ) ∧ makespan σ = 19 ∧
      ∀ τ, sumsq τ = sumsq σ → makespan τ ≤ 19 := by
  have h2 : sumsq ![0, 1, 2, 0, 1, 2] = 811 := by decide +kernel
  refine ⟨⟨![0, 1, 1, 2, 2, 2], by decide +kernel⟩, ?_, ⟨![0, 1, 2, 0, 1, 2], ?_, by decide +kernel, ?_⟩⟩
  · intro σ
    rw [tuple σ]
    exact lower _ _ _ _ _ _
  · intro τ
    rw [h2, tuple τ]
    exact sumsq_lower _ _ _ _ _ _
  · intro τ hτ
    rw [h2, tuple τ] at hτ
    rw [tuple τ]
    exact ties _ _ _ _ _ _ hτ
