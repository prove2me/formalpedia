-- Prove2me | solution 1 for Formalism.L2.NC.Read.frob_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:39.413792+00:00
-- url     : https://prove2.me/submissions/cb249f99-45e2-4494-ba7e-c087c5bc0d32

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Theorems.hex_c8.hex_64.Thm_Formalism_L2_NC_HC_At_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace Formalism.L2.NC
namespace Read
theorem _root_.solution {A K L : Type} [CommRing A] [CommRing K] [CommRing L]
    {pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω} {φ φ' : G E Ω →* Aˣ} {rd : A →+* K} {eL : L →+* K}
    {embC : L →+* ℂ} {χ : HC E} {w : ℤ} (h : Read pl φ rd eL embC χ w) (h' : Read pl φ' rd eL embC χ w)
    (hC : Function.Injective embC) :
    ∃ B : Finset (HeightOneSpectrum (𝓞 E)), ∀ P ∉ B, ∀ σ : G E Ω, IsFrob (F := E) (pl P) (normV P) σ →
      rd (φ σ : A) = rd (φ' σ : A) := by
  classical
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  refine ⟨B ∪ B', fun P hP σ hσ => ?_⟩
  obtain ⟨α, hα, x, hx, hs⟩ := hB P (fun h => hP (Finset.mem_union_left _ h))
  obtain ⟨α', hα', x', hx', hs'⟩ := hB' P (fun h => hP (Finset.mem_union_right _ h))
  have e : α = α' := hα.unique hα'
  have ex : x = x' := hC (by rw [hx, hx', e])
  rw [hs σ hσ, hs' σ hσ, ex]
end Read
end Formalism.L2.NC
