-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.third_constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:04:08.028399+00:00
-- url     : https://prove2.me/submissions/beb0eb4d-3944-4e43-a1ce-3bbe33030a03

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Theorems.hex_c3.hex_10.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_logx_nonneg
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91
import Theorems.hex_6e.hex_1d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_w___nonneg_20e004c37e91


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
theorem _root_.solution (L : SizeData₂ D) (C bo : ℝ) (hC : 0 ≤ C) (hbo : 0 ≤ bo) : 0 ≤ c3 L C bo := by
  unfold c3
  have h1 : 0 ≤ L.sc.b' / L.sc.x := div_nonneg (sc_b'_nonneg _) (sc_x_pos _).le
  have h2 := L.etaSz_pos
  have h3 : 0 ≤ C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 :=
    div_nonneg (mul_nonneg (mul_nonneg hC (sc_w''_nonneg _ _)) (logx_nonneg _)) (sc_delta1_pos _).le
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
