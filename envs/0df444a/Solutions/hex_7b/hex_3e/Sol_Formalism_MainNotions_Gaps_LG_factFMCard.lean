-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.factFMCard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:43:31.42029+00:00
-- url     : https://prove2.me/submissions/8c873873-aaa7-4f96-9167-b6bc68e05e1e

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_9c.hex_e7.Thm_Formalism_MainNotions_Gaps_LG_hs_val
import Theorems.hex_e9.hex_05.Thm_Formalism_MainNotions_Gaps_LG_hs_card
import Theorems.hex_8e.hex_6b.Thm_Formalism_MainNotions_Gaps_LG_fm_card
import Theorems.hex_90.hex_a6.Thm_Formalism_MainNotions_Gaps_LG_host_core
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_12.hex_e5.Thm_Formalism_MainNotions_Gaps_LevGap_T_split_of_levHyp
import Theorems.hex_f8.hex_35.Thm_Formalism_MainNotions_Gaps_LevGap_k_pos
import Theorems.hex_ad.hex_5e.Thm_Formalism_MainNotions_Gaps_LevGap_map_int_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution : FactFMCard := by
  intro R H T pz piG h v hv
  have hs := Formalism.MainNotions.Gaps.LevGap.T_split_of_levHyp H T pz piG h
  obtain ⟨s⟩ := host_core H T h.T_prime hs v hv
  obtain ⟨pzc, hpzc⟩ := Formalism.MainNotions.Gaps.LevGap.map_int_mem (H.conj : H.E →+* H.E) pz
  exact fm_card (hostPar H T pz piG) (Formalism.MainNotions.Gaps.LevGap.k_pos R) rfl pzc hpzc h.pz_norm h.T_prime.ne_zero v s
    (hs_val H T h.T_prime hs v hv) (hs_card H T h.T_prime hs v hv)
end Formalism.MainNotions.Gaps.LG
