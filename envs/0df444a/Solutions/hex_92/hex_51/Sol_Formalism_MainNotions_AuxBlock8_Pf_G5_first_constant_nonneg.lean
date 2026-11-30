-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.first_constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:17.018232+00:00
-- url     : https://prove2.me/submissions/581298a3-38d6-42d3-b9c0-55f796b6fce0

import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a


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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (L : SizeData₂ D) (C : ℝ) (hC : 0 ≤ C) : 0 ≤ c1 L C := by
  unfold c1 cG
  have := L.Sc_pos
  have := L.etaSz_pos
  have ha := sc_one_lt_a L.sc
  exact mul_nonneg (mul_nonneg hC (by linarith)) (Real.log_nonneg (by linarith))
end Formalism.MainNotions.AuxBlock8.Pf.G5
