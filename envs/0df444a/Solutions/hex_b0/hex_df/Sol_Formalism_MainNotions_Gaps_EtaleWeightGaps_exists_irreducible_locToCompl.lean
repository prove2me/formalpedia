-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_irreducible_locToCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:09:23.006152+00:00
-- url     : https://prove2.me/submissions/0a1bc1a5-2ee1-4c06-9481-386be4e6ea39

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_b7.hex_1e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_locToCompl_algebraMap
import Theorems.hex_c8.hex_e5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_irreducible_algebraMap_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution :
    ∃ ϖ : Localization.AtPrime v.asIdeal, Irreducible ϖ ∧ Irreducible (locToCompl K v ϖ) := by
  obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.intValuation_exists_uniformizer v
  have hirr := irreducible_algebraMap_int K v hπ
  have hloc : ∀ x : Localization.AtPrime v.asIdeal, IsUnit (locToCompl K v x) → IsUnit x := by
    intro x hx
    rcases IsLocalization.mk'_surjective v.asIdeal.primeCompl x with ⟨⟨r, t⟩, hrt⟩
    subst hrt
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime v.asIdeal) r t
    have hsu : IsUnit (algebraMap R (Localization.AtPrime v.asIdeal) (t : R)) := IsLocalization.map_units _ t
    have hfr : IsUnit (locToCompl K v (algebraMap R (Localization.AtPrime v.asIdeal) r)) := by
      rw [← hspec, map_mul]
      exact hx.mul (hsu.map _)
    rw [locToCompl_algebraMap, isUnit_algebraMap_int_iff] at hfr
    have hru : IsUnit (algebraMap R (Localization.AtPrime v.asIdeal) r) := IsLocalization.map_units _ ⟨r, hfr⟩
    rw [← hspec] at hru
    exact isUnit_of_mul_isUnit_left hru
  refine ⟨algebraMap R (Localization.AtPrime v.asIdeal) π, ⟨fun hu => hirr.not_isUnit ?_, ?_⟩, ?_⟩
  · rw [← locToCompl_algebraMap]
    exact hu.map _
  · intro y z hyz
    have h1 : algebraMap R (v.adicCompletionIntegers K) π = locToCompl K v y * locToCompl K v z := by
      rw [← locToCompl_algebraMap, hyz, map_mul]
    rcases hirr.isUnit_or_isUnit h1 with h | h
    · exact Or.inl (hloc y h)
    · exact Or.inr (hloc z h)
  · rw [locToCompl_algebraMap]
    exact hirr
end Formalism.MainNotions.Gaps.EtaleWeightGaps
