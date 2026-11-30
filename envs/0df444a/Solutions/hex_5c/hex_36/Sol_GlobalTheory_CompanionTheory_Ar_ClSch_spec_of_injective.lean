-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.spec_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:09:57.17634+00:00
-- url     : https://prove2.me/submissions/57a0dd69-99eb-40e4-8de6-7c31984a3e4e

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {B : Type} [CommRing B] (θ : B →+* Ω) (hθ : Function.Injective θ)
    (p : Spec (.of B)) : genPt (Spec.map (CommRingCat.ofHom θ)) ⤳ p := by
  refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
  intro b hb
  have h1 : θ b ∈ (IsLocalRing.closedPoint Ω).asIdeal := hb
  have h2 : θ b = 0 := by
    by_contra h
    exact ((IsLocalRing.mem_maximalIdeal _).1 h1) (isUnit_iff_ne_zero.2 h)
  rw [(map_eq_zero_iff θ hθ).1 h2]
  exact Ideal.zero_mem _
end GlobalTheory.CompanionTheory.Ar.ClSch
