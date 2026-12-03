-- Prove2me | solution 1 for LateralTheory.Fin.AdicDeg.etale_adic_degree_bound_of_adic_finiteness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:27:37.013465+00:00
-- url     : https://prove2.me/submissions/4fbc3b62-28e4-4b58-883f-4b3ba88aa5b5

import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
import Definitions.hex_c2.hex_1a.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfGlue
import Definitions.hex_44.hex_07.Def_Development_EtaleCohomology_KummerTheory_AdicAlgPf
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_70.hex_40.Def_Development_EtaleCohomology_KummerTheory_FinAdicDeg
import Theorems.hex_60.hex_ad.Thm_LateralTheory_Fin_AdicDeg_etale_adic_inverse_limit_comparison_holds
import Theorems.hex_b3.hex_c5.Thm_LateralTheory_Fin_AdicDeg_etale_adic_algebraic_comparison_holds
import Theorems.hex_85.hex_7f.Thm_LateralTheory_KummerTheory_AdicDeg_of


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
theorem _root_.solution : LateralTheory.KummerTheory.AdicDeg := by
  apply LateralTheory.KummerTheory.AdicDeg_of <;> first | exact etale_adic_inverse_limit_comparison_holds | exact etale_adic_algebraic_comparison_holds
end LateralTheory.Fin.AdicDeg
