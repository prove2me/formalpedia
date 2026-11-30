-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__orderOf_iotaH_4b9a44854464
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:13.117407+00:00
-- url     : https://prove2.me/submissions/3f86c9f7-2b14-4067-ada3-fdd11087ac0f

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_7b.hex_cf.Thm_Formalism_HC_Frame_orderOf_iota


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (φ : Formalism.HC.Frame) (h : φ.A) : orderOf (φ.iota h) = addOrderOf h := φ.orderOf_iota h
end Formalism.BasicNotions.Examples₂
