-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.factLb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:03:22.375162+00:00
-- url     : https://prove2.me/submissions/9da5f030-c9b8-4d52-8259-8c4dee2d580c

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Theorems.hex_d3.hex_88.Thm_Formalism_MainNotions_Gaps_LevGap_lbOK_of
import Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_Gaps_LevGap_finrank_hostE_eq
import Theorems.hex_f8.hex_35.Thm_Formalism_MainNotions_Gaps_LevGap_k_pos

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
open NumberField Formalism.UG Formalism.BasicNotions
open Formalism.MainNotions.Gaps.LG
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution : FactLb := by
  intro R H T pz piG h
  rw [← finrank_hostE_eq H]
  exact lbOK_of (k_pos R) (hostPar H T pz piG) rfl h.T_prime.ne_zero h.pz_norm
end Formalism.MainNotions.Gaps.LevGap
