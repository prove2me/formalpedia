-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.underPl_pullPl_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:15:16.889152+00:00
-- url     : https://prove2.me/submissions/98060ab2-a059-4f93-ae71-78518963940f

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_ca.hex_af.Thm_Formalism_MainNotions_Gaps_LevGap_coe_algebraMap_int
import Theorems.hex_8b.hex_36.Thm_Formalism_MainNotions_Gaps_LevGap_coe_smul_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
include hF
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) : underPl F (pullPl c w) = underPl F w := by
  apply HeightOneSpectrum.ext
  ext x
  rw [mem_underPl, mem_underPl, mem_pullPl]
  have : c • algebraMap (𝓞 F) (𝓞 E) x = algebraMap (𝓞 F) (𝓞 E) x := by
    apply RingOfIntegers.ext
    rw [coe_smul_int, coe_algebraMap_int]
    exact (hF _).1 (x : F).2
  rw [this]
end Formalism.MainNotions.Gaps.LevGap
