-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.ord_le_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:13:15.230993+00:00
-- url     : https://prove2.me/submissions/726cd558-04ba-4524-835d-bea6ac2b1c74

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (D : D7) (h : HH D) : addOrderOf h ≤ D.R.n := by
  have := addOrderOf_le_card_univ (x := h)
  rwa [Formalism.HC.Frame.card_A] at this
end Formalism.MainNotions.AuxBlock8.Pf
