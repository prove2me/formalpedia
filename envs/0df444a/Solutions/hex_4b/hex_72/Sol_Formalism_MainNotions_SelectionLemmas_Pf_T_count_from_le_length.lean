-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.count_from_le_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:07.728135+00:00
-- url     : https://prove2.me/submissions/8ade4b0e-dbc7-46bd-832c-1323b02c3d77

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_9a.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CountFromEqFilterLength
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
theorem _root_.solution (P : ℕ → Bool) (M x : ℕ) : countFrom P M x ≤ (latestList P M).length := by
  rw [count_from_eq_filter_length]
  exact List.length_filter_le _ _
end Formalism.MainNotions.SelectionLemmas.Pf.T
