-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:49:08.954398+00:00
-- url     : https://prove2.me/submissions/433960b4-bbfe-4086-80e6-4debab1434cb

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
namespace GlobalTheory.GenericFreeness
namespace HasBasisAway
theorem _root_.solution {a : R} (π : X →ₗ[R] M) (hπ : Function.Surjective π)
    (h : HasBasisAway a (⊥ : Submodule R M) ⊤) : HasBasisAway a (LinearMap.ker π) ⊤ := by
  obtain ⟨s, -, h2, h3⟩ := h
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  refine ⟨σ '' s, Set.subset_univ _, ?_, fun m _ => ?_⟩
  · apply LinearIndepOn.image_of_comp
    apply LinearIndepOn.of_comp (mapQ (LinearMap.ker π) ⊥ π le_rfl)
    have : (mapQ (LinearMap.ker π) ⊥ π le_rfl) ∘ (LinearMap.ker π).mkQ ∘ σ =
        (⊥ : Submodule R M).mkQ := by
      ext x
      change (⊥ : Submodule R M).mkQ (π (σ x)) = _
      rw [hσ x]
    rwa [this]
  · obtain ⟨n, hn⟩ := h3 (π m) trivial
    refine ⟨n, ?_⟩
    have : s = π '' (σ '' s) := by
      rw [Set.image_image]
      simp [hσ _]
    rw [bot_sup_eq, this, ← map_span, ← map_smul] at hn
    rw [sup_comm, ← comap_map_eq]
    exact hn
end HasBasisAway
end GlobalTheory.GenericFreeness
