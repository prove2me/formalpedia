-- Prove2me | solution 1 for GlobalTheory.KSplitIdent.trivial_isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:37:11.371485+00:00
-- url     : https://prove2.me/submissions/e8bd9f36-0e46-42db-b2d9-87b00a1bf366

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open Filter Topology Matrix
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a d : ℕ}

theorem solution (G : Type) [Group G] : (Representation.trivial ℂ G ℂ).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation (Representation.trivial ℂ G ℂ)).toSubmodule := trivial
    rw [← h] at h1
    have : (1 : ℂ) = 0 := h1
    exact one_ne_zero this
  · by_cases h : S.toSubmodule = ⊥
    · left; exact Subrepresentation.toSubmodule_injective h
    · right
      apply Subrepresentation.toSubmodule_injective
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
      apply eq_top_iff.2
      intro y _
      have : y = (y / x) • x := by rw [smul_eq_mul, div_mul_cancel₀ _ hx0]
      rw [this]
      exact S.toSubmodule.smul_mem _ hx

