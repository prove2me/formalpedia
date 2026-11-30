-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sc_one_lt_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:34:36.579046+00:00
-- url     : https://prove2.me/submissions/cb007200-7c83-4ceb-bdc1-1672f5e90d0a

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Theorems.hex_42.hex_5c.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_le_b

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) : 1 < s.a := by
  unfold Scale.a
  exact one_lt_mul_of_lt_of_le s.one_lt_alt (sc_one_le_b s)
end Formalism.MainNotions.AuxBlock8.Pf
