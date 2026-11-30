-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.frTruncFix_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:45:37.036187+00:00
-- url     : https://prove2.me/submissions/f39f5d57-3930-4ad9-a658-0b361d972320

import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_8a.hex_1e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFixAsm
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Theorems.hex_33.hex_a8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frRatio_holds
import Theorems.hex_fd.hex_dd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frTruncFix_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution : FrTruncFixSt := frTruncFix_of frRatio_holds
end Formalism.MainNotions.ModuliIntegralCharts.H1
