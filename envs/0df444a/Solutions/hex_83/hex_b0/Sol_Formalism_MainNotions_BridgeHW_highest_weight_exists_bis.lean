-- Prove2me | solution 1 for Formalism.MainNotions.BridgeHW.highest_weight_exists_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:10:50.838092+00:00
-- url     : https://prove2.me/submissions/b1c39c0d-b2a1-4970-8f0a-f7aa6ed42d98

import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeHW
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace Formalism.MainNotions.BridgeHW
theorem _root_.solution [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.HighestWeightExists] : DiscreteSeriesWeylDimension.HighestWeightExists := Fact.out
end Formalism.MainNotions.BridgeHW
