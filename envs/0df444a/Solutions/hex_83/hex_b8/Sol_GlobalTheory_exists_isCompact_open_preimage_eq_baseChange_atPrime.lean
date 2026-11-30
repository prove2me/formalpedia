-- Prove2me | solution 1 for GlobalTheory.exists_isCompact_open_preimage_eq_baseChange_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:22:55.323815+00:00
-- url     : https://prove2.me/submissions/f815572f-cfc6-4483-bb08-0fd8e4fd4fc0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenDescendsLocalizationPullback
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_exists_isCompact_open_preimage_eq_of_isInducing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (T : Scheme.{0}) (π : T ⟶ Sp R) (U' : (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).Opens), IsCompact (U' : Set (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) : Scheme.{0})) → ∃ U₀ : T.Opens, IsCompact (U₀ : Set T) ∧ pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) ⁻¹ᵁ U₀ = U' := by
  intro R _ q T π U' hU'
  have h₀ : IsPreimmersion (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) :=
    IsPreimmersion.of_isLocalization q.asIdeal.primeCompl
  have : IsPreimmersion (pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))) :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) (IsPullback.of_hasPullback _ _).flip h₀
  obtain ⟨V, hVo, hVc, h⟩ := exists_isCompact_open_preimage_eq_of_isInducing
    (pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).isEmbedding.isInducing U'.isOpen hU'
  exact ⟨⟨V, hVo⟩, hVc, TopologicalSpace.Opens.ext h⟩
end GlobalTheory
