-- Prove2me | solution 1 for GlobalTheory.LieDual.exists_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:50:42.897735+00:00
-- url     : https://prove2.me/submissions/7c8d63b7-da66-4082-9d53-3cb21817a9fa

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open scoped CategoryTheory.Obj

theorem solution {K : Type} [Field K] {L G : Type} {F : Type 1} [AddCommGroup L] [Module K L]
    [AddCommGroup G] [Module K G] [AddCommGroup F] [Module K F] [Module.Finite K L] [Module.Finite K G]
    (hd : Module.finrank K L = Module.finrank K G) (c : F →ₗ[K] G) (hs : Function.Surjective c)
    (l : L →ₗ[K] Module.Dual K F) (hl : Function.Injective l)
    (hf : ∀ v, ∃ ψ : Module.Dual K G, ∀ f, ψ (c f) = l v f) (ψ : Module.Dual K G) :
    ∃ v, ∀ f, l v f = ψ (c f) := by
  have hinj : Function.Injective c.dualMap := LinearMap.dualMap_injective_of_surjective hs
  have hle : LinearMap.range l ≤ LinearMap.range c.dualMap := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨ψ', h⟩ := hf v
    exact ⟨ψ', by ext f; simp [h]⟩
  haveI : FiniteDimensional K (Module.Dual K G) := inferInstance
  haveI : FiniteDimensional K (LinearMap.range c.dualMap) := inferInstance
  have hfin : Module.finrank K (LinearMap.range l) = Module.finrank K (LinearMap.range c.dualMap) := by
    rw [LinearMap.finrank_range_of_inj hl, LinearMap.finrank_range_of_inj hinj, hd,
      Subspace.dual_finrank_eq]
  have heq : LinearMap.range l = LinearMap.range c.dualMap :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  have hmem : c.dualMap ψ ∈ LinearMap.range l := by
    rw [heq]; exact LinearMap.mem_range_self _ _
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, fun f => by rw [hv]; rfl⟩
