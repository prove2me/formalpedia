-- Prove2me | solution 1 for GlobalTheory.IntGauge.exists_ball
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:40:55.959061+00:00
-- url     : https://prove2.me/submissions/a7e09116-457c-483a-9474-3dd0ff8eb0a4

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution (C : Type) [NormedField C] [IsUltrametricDist C] : ∃ S : ValuationSubring C, ∀ x, x ∈ S ↔ ‖x‖ ≤ 1 := by
  refine ⟨{ carrier := {x | ‖x‖ ≤ 1}
            mul_mem' := ?_
            one_mem' := by simp
            add_mem' := ?_
            zero_mem' := by simp
            neg_mem' := ?_
            mem_or_inv_mem' := ?_ }, fun x => Iff.rfl⟩
  · intro x y hx hy
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  · intro x y hx hy
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  · intro x hx
    simpa using hx
  · intro x
    simp only [Subsemiring.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_setOf_eq, norm_inv]
    rcases le_total ‖x‖ 1 with h | h
    · exact Or.inl h
    · right; exact inv_le_one_of_one_le₀ h
