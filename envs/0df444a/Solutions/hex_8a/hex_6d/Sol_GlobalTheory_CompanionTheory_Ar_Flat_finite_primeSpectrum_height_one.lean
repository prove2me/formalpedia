-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.finite_primeSpectrum_height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:18:07.930963+00:00
-- url     : https://prove2.me/submissions/8b7a9b53-c37e-4f78-9239-46b3795050b7

import Mathlib
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {a : A} (ha : a ≠ 0) :
    {P : PrimeSpectrum A | a ∈ P.asIdeal ∧ P.asIdeal.height = 1}.Finite := by
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {a})).preimage
    (f := PrimeSpectrum.asIdeal) (fun _ _ _ _ h => PrimeSpectrum.ext h)).subset ?_
  rintro ⟨P, hP⟩ ⟨haP, h1⟩
  simp only at haP h1
  refine ⟨⟨hP, (Ideal.span_singleton_le_iff_mem _).mpr haP⟩, fun Q hQ hQP => ?_⟩
  have := hQ.1
  have haQ : a ∈ Q := (Ideal.span_singleton_le_iff_mem _).mp hQ.2
  have hQ0 : Q ≠ ⊥ := fun h => ha (by rw [h] at haQ; exact haQ)
  have hQ1 : P.height ≤ Q.height := by
    rw [h1]
    exact Order.one_le_iff_ne_zero.mpr (fun h => hQ0 (Ideal.height_eq_zero_iff_eq_bot.mp h))
  exact (Ideal.eq_of_le_of_height_le (I := Q) hQP hQ1).ge
end GlobalTheory.CompanionTheory.Ar.Flat
