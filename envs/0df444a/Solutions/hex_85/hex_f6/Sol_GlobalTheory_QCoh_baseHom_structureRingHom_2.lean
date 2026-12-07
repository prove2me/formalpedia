-- Prove2me | solution 2 for GlobalTheory.QCoh.baseHom_structureRingHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:40.770602+00:00
-- url     : https://prove2.me/submissions/88588ad8-c4fa-4d73-a33c-fa804aed6177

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
theorem solution {R : CommRingCat.{u}} (f : X ⟶ Spec R) (U : X.Opens) :
    baseHom U (structureRingHom f) = ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top).hom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
