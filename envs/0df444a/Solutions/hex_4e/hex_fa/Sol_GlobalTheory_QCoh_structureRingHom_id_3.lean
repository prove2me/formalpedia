-- Prove2me | solution 3 for GlobalTheory.QCoh.structureRingHom_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:11.106496+00:00
-- url     : https://prove2.me/submissions/f57301a9-93f5-43d9-bb6e-ebead499bffb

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold structureRingHom; try unfold Spec; try unfold Scheme; first | rfl | simp_all | ring | omega | grind | aesop)
