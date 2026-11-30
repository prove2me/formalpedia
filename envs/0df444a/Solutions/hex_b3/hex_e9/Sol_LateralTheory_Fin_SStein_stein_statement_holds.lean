-- Prove2me | solution 1 for LateralTheory.Fin.SStein.stein_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:22.603149+00:00
-- url     : https://prove2.me/submissions/32493a3a-4b11-4433-9c07-b380228859dd

import Definitions.hex_6f.hex_fb.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf
import Definitions.hex_31.hex_6a.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSStein
import Theorems.hex_23.hex_4b.Thm_LateralTheory_Q_SSteinT_SStein_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SStein
namespace LateralTheory.Fin.SStein
theorem _root_.solution : UpperTheory.V.ZK.SStein := by
  apply LateralTheory.Q.SSteinT.SStein_of
end LateralTheory.Fin.SStein
