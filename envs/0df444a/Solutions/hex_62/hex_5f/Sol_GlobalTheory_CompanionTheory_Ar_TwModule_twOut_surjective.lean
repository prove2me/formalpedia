-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwModule.twOut_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:05:19.976786+00:00
-- url     : https://prove2.me/submissions/1d8c3987-e610-48bf-a3df-6df5025bc1da

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwModule
open GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]
namespace GlobalTheory.CompanionTheory.Ar.TwModule
theorem _root_.solution {n : ℕ} (f : (Fin n → O) →ₗ[O] L) (hf : Function.Surjective f) :
    Function.Surjective (twOut s L f) := by
  intro x
  obtain ⟨v, hv⟩ := hf (show L from x)
  refine ⟨fun i => s.symm (v i), ?_⟩
  show f (fun i => s (s.symm (v i))) = (show L from x)
  simpa using hv
end GlobalTheory.CompanionTheory.Ar.TwModule
