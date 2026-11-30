-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.free_of_isLocalizedModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:02:49.435176+00:00
-- url     : https://prove2.me/submissions/e4115380-5ee2-4294-a49c-57efd848e9be

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis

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
theorem _root_.solution {a : R}
    (h : HasBasisAway a (⊥ : Submodule R M) ⊤) (S : Submonoid R) (ha : a ∈ S)
    (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    {Mₛ : Type*} [AddCommGroup Mₛ] [Module R Mₛ] [Module Rₛ Mₛ] [IsScalarTower R Rₛ Mₛ]
    (f : M →ₗ[R] Mₛ) [IsLocalizedModule S f] : Module.Free Rₛ Mₛ := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨b⟩ := hs.exists_basis S ha Rₛ f
  exact .of_basis b
end HasBasisAway
end GlobalTheory.GenericFreeness
