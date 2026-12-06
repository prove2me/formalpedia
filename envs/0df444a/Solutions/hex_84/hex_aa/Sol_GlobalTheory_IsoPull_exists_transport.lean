-- Prove2me | solution 1 for GlobalTheory.IsoPull.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:27.618083+00:00
-- url     : https://prove2.me/submissions/0c5a7d85-2387-4d3b-bead-e1fe0b238819

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
import Theorems.hex_e9.hex_89.Thm_GlobalTheory_IsoPull_hasInfChar_pullSub
import Theorems.hex_72.hex_3a.Thm_GlobalTheory_IsoPull_hasSat_pullSub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M]
  {a : ℕ} (e : K ≃+* M)
theorem solution : ∀ (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] (e : K ≃+* M) (a : ℕ) (π : CuspSub K a), ∃ π' : CuspSub M a, (∀ (τ : M →+* ℂ) (m : Multiset ℂ), π.HasInfChar (τ.comp e.toRingHom) m → π'.HasInfChar τ m) ∧ ∀ (v : HeightOneSpectrum (𝓞 K)) (B : Multiset ℂˣ), (CG.mk π).HasSat v B → (CG.mk π').HasSat (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) B := by
  exact fun _ _ _ _ _ _ _ _ e _ π => ⟨pullSub e.symm π, fun _ _ h => hasInfChar_pullSub e.symm h,
    fun _ _ h => hasSat_pullSub e.symm (fun _ => Iff.rfl) h⟩
