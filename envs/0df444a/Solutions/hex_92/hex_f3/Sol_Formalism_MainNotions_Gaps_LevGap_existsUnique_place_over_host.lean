-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.existsUnique_place_over_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:06:33.273695+00:00
-- url     : https://prove2.me/submissions/022467fb-2cdb-47e1-a323-e575224d1676

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_3e.hex_6c.Thm_Formalism_MainNotions_Gaps_LevGap_mem_F_iff
import Theorems.hex_96.hex_a3.Thm_Formalism_MainNotions_Gaps_LevGap_existsUnique_place_over
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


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
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 H.E) | (p : 𝓞 H.E) ∈ v.asIdeal}.ncard = Module.finrank ℚ H.E)
    (pz : 𝓞 H.E) (hpz : (pz : H.E) * H.conj (pz : H.E) = (p : H.E))
    (v : HeightOneSpectrum (𝓞 H.F)) (hv : (p : 𝓞 H.F) ∈ v.asIdeal) :
    ∃! w : HeightOneSpectrum (𝓞 H.E), underPl H.F w = v ∧ pz ∈ w.asIdeal :=
  existsUnique_place_over H.conj (mem_F_iff H) (conj_conj H) p hp hs pz hpz v hv
end Formalism.MainNotions.Gaps.LevGap
