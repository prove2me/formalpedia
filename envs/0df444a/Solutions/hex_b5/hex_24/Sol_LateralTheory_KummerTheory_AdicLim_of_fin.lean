-- Prove2me | solution 1 for LateralTheory.KummerTheory.AdicLim_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:42:29.232545+00:00
-- url     : https://prove2.me/submissions/28cfe341-1480-41ea-8455-be554f18b50d

import Definitions.hex_61.hex_83.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfCok
import Definitions.hex_c2.hex_1a.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfGlue
import Theorems.hex_ab.hex_7b.Thm_LateralTheory_KummerTheory_AdicCok_holds
import Theorems.hex_65.hex_44.Thm_LateralTheory_KummerTheory_AdicKer_holds
import Theorems.hex_29.hex_26.Thm_LateralTheory_KummerTheory_AdicLim_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution (hF : AdicFin) : AdicLim := AdicLim_of AdicKer_holds hF AdicCok_holds
end LateralTheory.KummerTheory
