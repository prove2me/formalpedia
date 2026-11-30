-- Prove2me | solution 1 for LateralTheory.KummerTheory.LHCut.lh_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:01.621675+00:00
-- url     : https://prove2.me/submissions/8b556745-1e41-4fac-8154-866a56057661

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Theorems.hex_40.hex_ee.Thm_LateralTheory_KummerTheory_LHCut_ghostSec_of
import Theorems.hex_3e.hex_50.Thm_LateralTheory_KummerTheory_LHCut_glob_of
import Theorems.hex_fd.hex_e2.Thm_LateralTheory_KummerTheory_LHCut_goal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
namespace LateralTheory.KummerTheory.LHCut
theorem _root_.solution (hD : Dict) (hG : Ghost) (h1 : LocKer) (h2 : LocCok) (h3 : LocCone) (h4 : ExIso) (h5 : ConeCx) (h6 : Corep)
    (h7 : HomKill) : LH :=
  goal_of hD h1 h2 h3 (glob_of h5 (ghostSec_of hG h6 h7)) h4
end LateralTheory.KummerTheory.LHCut
