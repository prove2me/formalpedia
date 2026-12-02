-- Prove2me | solution 1 for LateralTheory.E.CompositionGoal.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:31:50.666151+00:00
-- url     : https://prove2.me/submissions/80ec6ea2-f347-4238-931e-543947747f71

import Definitions.hex_3e.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanComparison
import Definitions.hex_c1.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_CompositionGoal
import Theorems.hex_77.hex_cf.Thm_LateralTheory_E_CompPf_Comp_of
import Theorems.hex_a9.hex_22.Thm_LateralTheory_E_TruncationIsoComparison_Comp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.CompositionGoal
namespace LateralTheory.E.CompositionGoal
theorem _root_.solution : LateralTheory.E.SHExistsPf.Comp := LateralTheory.E.TruncationIsoComparison.Comp_of
end LateralTheory.E.CompositionGoal
