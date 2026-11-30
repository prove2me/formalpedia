-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.expActOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:13:59.39923+00:00
-- url     : https://prove2.me/submissions/b3f8f69d-012b-469b-8e10-895e286af1cd

import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Definitions.hex_a5.hex_b0.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActPf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Theorems.hex_f7.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_expActOf_of_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hE : LinEigSt) : ExpActOfSt := expActOf_of_eig hE
end Formalism.MainNotions.ModuliIntegralCharts.H1
