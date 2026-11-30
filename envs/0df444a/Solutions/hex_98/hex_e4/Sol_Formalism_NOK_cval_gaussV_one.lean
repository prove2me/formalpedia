-- Prove2me | solution 1 for Formalism.NOK.cval_gaussV_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:06:58.986551+00:00
-- url     : https://prove2.me/submissions/4f4c86b1-1616-4c30-bb20-d51e728513e5

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.NOK
theorem _root_.solution (hU : GaussUnit) {x : ℝ} (hx : 0 ≤ x) :
    gaussV x (1 : PowerSeries O) = 0 := hU O x hx 1 isUnit_one
end Formalism.NOK
