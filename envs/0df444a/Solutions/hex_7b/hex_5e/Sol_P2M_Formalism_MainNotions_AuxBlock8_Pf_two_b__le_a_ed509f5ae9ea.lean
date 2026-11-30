-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:44:26.250748+00:00
-- url     : https://prove2.me/submissions/e422e705-f8e4-4da8-98cb-f936082d2665

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) : 2 * s.b' ≤ s.a := by
  have hy : 1 < s.x ^ (s.eps / 3) := Real.one_lt_rpow s.one_lt_alt (by linarith [s.eps_pos])
  have hX : 2 ≤ s.X' := by
    unfold Scale.X'
    linarith [Real.add_one_le_exp (s.x ^ (s.eps / 3))]
  have ha : 0 < s.a := by linarith [sc_one_lt_a s]
  unfold Scale.b'
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith
end Formalism.MainNotions.AuxBlock8.Pf
