-- Prove2me | solution 1 for LateralTheory.Fin.AdicDeg.etale_adic_cohomology_finiteness_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T01:31:15.17503+00:00
-- url     : https://prove2.me/submissions/808c2bcb-580d-469a-bc5a-b5f0ecde67b9

import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
import Definitions.hex_c2.hex_1a.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfGlue
import Definitions.hex_44.hex_07.Def_Development_EtaleCohomology_KummerTheory_AdicAlgPf
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_70.hex_40.Def_Development_EtaleCohomology_KummerTheory_FinAdicDeg
import Theorems.hex_8b.hex_70.Thm_LateralTheory_EWeil_AdicFinPf_AdicFin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.AdicDeg
namespace LateralTheory.Fin.AdicDeg
theorem _root_.solution : LateralTheory.KummerTheory.AdicFin := by
  apply LateralTheory.EWeil.AdicFinPf.AdicFin_of
end LateralTheory.Fin.AdicDeg
