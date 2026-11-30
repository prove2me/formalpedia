-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.latest_list_get_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:10:04.698132+00:00
-- url     : https://prove2.me/submissions/1905b92f-bb49-4783-ad8a-579a4a746880

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_9a.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CountFromEqFilterLength
import Theorems.hex_a3.hex_88.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_filter_ge_get_eq_take
import Theorems.hex_02.hex_78.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_mem_latest_list
import Theorems.hex_c5.hex_db.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_latest_list_pairwise_gt
import Theorems.hex_03.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_count_from_eq_filter_length

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
open Formalism.InvariantFactorPaths
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
theorem _root_.solution (P : ℕ → Bool) (M e : ℕ) (he : e < (latestList P M).length) :
    ((1 ≤ (latestList P M)[e] ∧ (latestList P M)[e] ≤ M) ∧ P (latestList P M)[e] = true) ∧
      countFrom P M (latestList P M)[e] = e + 1 := by
  refine ⟨(mem_latest_list P M _).1 (List.getElem_mem _), ?_⟩
  rw [count_from_eq_filter_length, filter_ge_get_eq_take _ (latest_list_pairwise_gt P M) e he, List.length_take]
  omega
end Formalism.MainNotions.SelectionLemmas.Pf.T
