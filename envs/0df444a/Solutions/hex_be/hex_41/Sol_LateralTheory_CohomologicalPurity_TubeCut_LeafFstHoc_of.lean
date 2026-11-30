-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafFstHoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:16.059587+00:00
-- url     : https://prove2.me/submissions/c3156fd0-bb16-4c75-8095-ea8090a5236e

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
import Theorems.hex_03.hex_3f.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDiscPb
import Theorems.hex_7a.hex_55.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDiscSum_ryrx
import Theorems.hex_e0.hex_41.Thm_LateralTheory_CohomologicalPurity_TubeCut_etale_first_hocolim_descent_of_discrete_pullback_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hL : LeafLevel) (hS : LeafSum) (hU : LeafUnivSum) : LeafFstHoc :=
  etale_first_hocolim_descent_of_discrete_pullback_sum hL hS leafDiscPb leafDiscSum_ryrx hU
end LateralTheory.CohomologicalPurity.TubeCut
