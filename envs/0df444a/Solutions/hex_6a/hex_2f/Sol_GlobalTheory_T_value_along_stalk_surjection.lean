-- Prove2me | solution 1 for GlobalTheory.T.value_along_stalk_surjection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:10.577583+00:00
-- url     : https://prove2.me/submissions/8dcb2577-ef13-4077-9871-0032f69fffb8

import Mathlib
import Definitions.hex_fb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueAlongStalkSurjection
import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_d9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueAlongStalkSurjectionStatement
import Theorems.hex_af.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ValLift_valAt_of_stalkMap_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X₀ X' : Scheme.{0}) (Ω R : Type) [Field Ω] [CommRing R] [IsLocalRing R] (ξ : Spec (CommRingCat.of Ω) ⟶ X₀) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (π : X' ⟶ X₀) (z : Spec (CommRingCat.of R) ⟶ X') (a : Ω) (r : R), ξ' ≫ π = ξ → Function.Surjective (π.stalkMap (centre z)).hom → ValAt ξ' z a r → ValAt ξ (z ≫ π) a r := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.ValLift.valAt_of_stalkMap_surjective | exact GlobalTheory.CompanionTheory.Ar.Flat.ValLift.valAt_of_stalkMap_surjective | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.ValLift.valAt_of_stalkMap_surjective <;> assumption)
end _root_.GlobalTheory.T
