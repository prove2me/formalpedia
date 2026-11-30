-- Prove2me | solution 1 for GlobalTheory.QCoh.IsFlatOver.biprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:56:31.406414+00:00
-- url     : https://prove2.me/submissions/5a377cbb-a6ad-4377-ae99-772d4a6dfe41

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_01.hex_de.Thm_GlobalTheory_QCoh_IsFlatOver_of_sum_eq_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
variable {R : Type*} [CommRing R] (ρ : R →+* Γ(X, ⊤))
variable {ρ}
namespace GlobalTheory.QCoh
namespace IsFlatOver
theorem _root_.solution (hF : IsFlatOver F ρ) (hG : IsFlatOver G ρ) : IsFlatOver (F ⊞ G) ρ :=
  .of_sum_eq_id (ι := Bool) (A := fun b ↦ b.casesOn F G)
    (fun b ↦ b.casesOn Limits.biprod.fst Limits.biprod.snd)
    (fun b ↦ b.casesOn Limits.biprod.inl Limits.biprod.inr)
    (by rw [Fintype.sum_bool, add_comm]; exact Limits.biprod.total) fun b ↦ b.casesOn hF hG
end IsFlatOver
end GlobalTheory.QCoh
