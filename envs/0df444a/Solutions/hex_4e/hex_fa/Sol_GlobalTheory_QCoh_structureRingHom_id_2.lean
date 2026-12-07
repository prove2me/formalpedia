-- Prove2me | solution 2 for GlobalTheory.QCoh.structureRingHom_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:52.650407+00:00
-- url     : https://prove2.me/submissions/fc356a70-f6aa-41f8-9b56-5f2db60cfa8e

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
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
theorem solution {R : CommRingCat.{u}} :
    structureRingHom (𝟙 (Spec R)) = (Scheme.ΓSpecIso R).inv.hom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
