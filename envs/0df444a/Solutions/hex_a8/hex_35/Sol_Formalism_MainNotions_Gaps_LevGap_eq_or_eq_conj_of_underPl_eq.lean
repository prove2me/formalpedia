-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.eq_or_eq_conj_of_underPl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:15:10.670551+00:00
-- url     : https://prove2.me/submissions/1ce48cb4-3385-4eca-9f79-b1d9ddebb846

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_ec.hex_80.Thm_Formalism_MainNotions_Gaps_LevGap_exists_int_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] (F : Subfield E) [NumberField F]
variable {F} (c : E ≃ₐ[ℚ] E) (hF : ∀ x : E, x ∈ F ↔ c x = x) (hc : ∀ x : E, c (c x) = x)
include hF hc
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (w w' : HeightOneSpectrum (𝓞 E)) (h : underPl F w = underPl F w') :
    w' = w ∨ w' = pullPl c w := by
  have hsub : (w'.asIdeal : Set (𝓞 E)) ⊆ (w.asIdeal : Set (𝓞 E)) ∪ ((pullPl c w).asIdeal : Set (𝓞 E)) := by
    intro x hx
    have hy : ((x * c • x : 𝓞 E) : E) ∈ F := by
      rw [hF]
      show c ((x : E) * c (x : E)) = (x : E) * c (x : E)
      rw [map_mul, hc, mul_comm]
    obtain ⟨y', hy'⟩ := exists_int_of_mem F _ hy
    have h1 : y' ∈ (underPl F w').asIdeal := by
      rw [mem_underPl, hy']; exact w'.asIdeal.mul_mem_right _ hx
    rw [← h, mem_underPl, hy'] at h1
    rcases w.isPrime.mem_or_mem h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ((mem_pullPl c w x).2 h2)
  have hmax : w'.asIdeal.IsMaximal := w'.isMaximal
  rcases Ideal.subset_union.1 hsub with h1 | h1
  · exact Or.inl (HeightOneSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top h1))
  · exact Or.inr (HeightOneSpectrum.ext (hmax.eq_of_le (pullPl c w).isPrime.ne_top h1))
end Formalism.MainNotions.Gaps.LevGap
