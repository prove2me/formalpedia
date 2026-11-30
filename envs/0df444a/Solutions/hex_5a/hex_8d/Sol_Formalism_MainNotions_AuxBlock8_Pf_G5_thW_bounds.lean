-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.thW_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:44:00.088629+00:00
-- url     : https://prove2.me/submissions/f4848e30-7499-44c2-91f0-50958f92a739

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_k_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (D : D7) (s : Scale) : 0 < thW D s ∧ thW D s ≤ 1 / 5 := by
  have hk := k_ge D
  have hx : 1 ≤ s.x ^ (Scale.A / 2) :=
    Real.one_le_rpow s.one_lt_alt.le (by norm_num [Scale.A])
  have h5 : (5 : ℝ) ≤ (D.R.k : ℝ) * s.x ^ (Scale.A / 2) := by nlinarith
  have hpos : 0 < (D.R.k : ℝ) * s.x ^ (Scale.A / 2) := by linarith
  unfold thW
  exact ⟨one_div_pos.mpr hpos, one_div_le_one_div_of_le (by norm_num) h5⟩
end Formalism.MainNotions.AuxBlock8.Pf.G5
