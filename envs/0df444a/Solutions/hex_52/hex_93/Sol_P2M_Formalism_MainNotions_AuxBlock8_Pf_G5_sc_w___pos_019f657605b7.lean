-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:32:50.252186+00:00
-- url     : https://prove2.me/submissions/2b1636dc-3064-431c-bbdd-ab0ae2861af2

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Theorems.hex_0a.hex_d3.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_b__pos_afa576e3d5e1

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
theorem _root_.solution (s : Scale) (n : ℕ) (hn : 1 ≤ n) : 0 < s.w'' n := by
  have hx : 0 < s.x := by linarith [s.one_lt_alt]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Scale.w''
  exact div_pos (sc_b'_pos s) (mul_pos hx hn')
end Formalism.MainNotions.AuxBlock8.Pf.G5
