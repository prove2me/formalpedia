-- Prove2me | solution 1 for P2M_LateralTheory_E_E4_LeafOrdInfLocal_of__ec6328c2aa38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:09.438682+00:00
-- url     : https://prove2.me/submissions/d3058814-cf45-45f0-914f-97158ce28af8

import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
import Definitions.hex_c8.hex_78.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf
import Theorems.hex_6d.hex_1e.Thm_LateralTheory_E_E4_LeafOrdInfLocal_of
import Theorems.hex_09.hex_72.Thm_LateralTheory_E_E4_integral_after_clearing_polynomial_denominators_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution (h1 : LeafFinInf) (h2 : LeafFinVal) : LeafOrdInfLocal :=
  LeafOrdInfLocal_of h1 h2 integral_after_clearing_polynomial_denominators_holds
end LateralTheory.E.E4
