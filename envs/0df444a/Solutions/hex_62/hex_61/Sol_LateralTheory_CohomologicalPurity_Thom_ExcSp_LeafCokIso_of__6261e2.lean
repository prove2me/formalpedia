-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.LeafCokIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:15:44.561748+00:00
-- url     : https://prove2.me/submissions/7eb49773-78ca-4a6e-bdff-3d07d6ddacab

import Definitions.hex_55.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCokIsoPf
import Definitions.hex_df.hex_7c.Def_Development_EtaleCohomology_CohomologicalPurity_IsPullbackOfApp
import Theorems.hex_2c.hex_61.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafFreePb
import Theorems.hex_72.hex_71.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafCokIso_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution : LeafCokIso := leafCokIso_of leafFreePb
end LateralTheory.CohomologicalPurity.Thom.ExcSp
