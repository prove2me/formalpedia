-- Prove2me | solution 1 for LateralTheory.KummerTheory.AdicCok_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:32:07.832883+00:00
-- url     : https://prove2.me/submissions/7d9b8a74-c457-429e-bb60-f09d308df72c

import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
import Definitions.hex_61.hex_83.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfCok
import Theorems.hex_76.hex_96.Thm_LateralTheory_KummerTheory_CokPf_cok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution : AdicCok := fun hA l _ E i hB hFin n _ => CokPf.cok l hA E i hB hFin n
end LateralTheory.KummerTheory
