-- Prove2me | solution 1 for GlobalTheory.Mem.Num.Chosen.iota_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:21.52134+00:00
-- url     : https://prove2.me/submissions/f1f2ce53-7836-4983-a385-3ff83d4f4cf6

import Mathlib
import Definitions.hex_6b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EvenCeil
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Num
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits NumberField
open GlobalTheory.Mem.Num.Chosen
namespace GlobalTheory.Mem.Num.Chosen
theorem _root_.solution (φ : Formalism.HC.Frame) (t : φ.A) : φ.iotaInv (φ.tau1 t).2 = t := rfl
end GlobalTheory.Mem.Num.Chosen
