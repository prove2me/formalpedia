-- Prove2me | solution 1 for LateralTheory.E.E4.LeafUnitsFG_of_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:39.558571+00:00
-- url     : https://prove2.me/submissions/03db6753-f540-4807-ae48-6c16dbd2fa00

import Definitions.hex_4a.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfA
import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
import Theorems.hex_78.hex_63.Thm_LateralTheory_E_E4_LeafUnitsFG_of
import Theorems.hex_61.hex_7b.Thm_LateralTheory_E_E4_LeafUnitsOrd_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
namespace LateralTheory.E.E4
theorem _root_.solution (h : LeafUnitsOrdCurve) : LeafUnitsFG := LeafUnitsFG_of (LeafUnitsOrd_of h)
end LateralTheory.E.E4
