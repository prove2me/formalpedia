-- Prove2me | solution 1 for UpperTheory.HF.LocStab.exists_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:11:01.430635+00:00
-- url     : https://prove2.me/submissions/c6d1a16f-62a5-4651-bfe8-445aa3372069

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
namespace UpperTheory.HF.LocStab
theorem _root_.solution (v : HeightOneSpectrum (𝓞 E)) (a b : 𝓞 E) :
    ∃ d t : 𝓞 E, d ∉ v.asIdeal ∧ (d * b = t * a ∨ d * a = t * b) := by
  let A := Localization.AtPrime v.asIdeal
  haveI : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 E) v.ne_bot A
  have hinj : Function.Injective (algebraMap (𝓞 E) A) :=
    IsLocalization.injective A v.asIdeal.primeCompl_le_nonZeroDivisors
  obtain ⟨z, hz⟩ := ValuationRing.cond (algebraMap (𝓞 E) A a) (algebraMap (𝓞 E) A b)
  obtain ⟨⟨t, d⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl z
  refine ⟨d, t, d.2, ?_⟩
  have hs := IsLocalization.mk'_spec A t d
  rcases hz with hz | hz
  · left
    apply hinj
    simp only [map_mul]
    rw [← hz, ← hs]
    ring
  · right
    apply hinj
    simp only [map_mul]
    rw [← hz, ← hs]
    ring
end UpperTheory.HF.LocStab
