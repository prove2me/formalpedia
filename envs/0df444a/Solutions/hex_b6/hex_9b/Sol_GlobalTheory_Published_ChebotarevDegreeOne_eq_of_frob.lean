-- Prove2me | solution 1 for GlobalTheory.Published.ChebotarevDegreeOne.eq_of_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:38.458901+00:00
-- url     : https://prove2.me/submissions/aa9aff94-1f51-4481-97d5-1391ffdff714

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Theorems.hex_a9.hex_59.Thm_GlobalTheory_Published_ChebotarevDegreeOne_dense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
namespace GlobalTheory.Published
namespace ChebotarevDegreeOne
theorem _root_.solution (h : ChebotarevDegreeOne) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : S.Finite) {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f f' : G F Ω → Y} (hf : Continuous f)
    (hf' : Continuous f')
    (he : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.asIdeal.inertiaDeg ℤ = 1 → ∀ B : ValuationSubring Ω,
      IsPlaceOver B v → ∀ σ, IsFrob B (normV v) σ → f σ = f' σ) : f = f' :=
  Continuous.ext_on (h.dense hS) hf hf' fun σ ⟨v, hv, hd, B, hB, hσ⟩ => he v hv hd B hB σ hσ
end ChebotarevDegreeOne
end GlobalTheory.Published
