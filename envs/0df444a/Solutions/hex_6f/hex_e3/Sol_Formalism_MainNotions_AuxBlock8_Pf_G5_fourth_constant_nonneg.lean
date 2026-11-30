-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.fourth_constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:49.001205+00:00
-- url     : https://prove2.me/submissions/113e6fc4-289d-481b-8289-1631c257c578

import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Theorems.hex_65.hex_5e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_La_nonneg
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_k_ge
import Theorems.hex_c3.hex_10.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_logx_nonneg
import Theorems.hex_4b.hex_d2.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_p0_pos
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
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
theorem _root_.solution (K : Consts) (hK : 0 ≤ K.La) (L : SizeData₂ D) (C : ℝ) (hC : 0 ≤ C) : 0 ≤ c4 K L C := by
  unfold c4
  have hk := k_ge D
  have ha := sc_one_lt_a L.sc
  have hLa := La_nonneg K hK L.sc
  have hP0 := p0_pos D L.sc
  exact mul_nonneg (mul_nonneg hC (logx_nonneg _))
    (add_nonneg (div_nonneg (mul_nonneg hLa (by linarith)) (by linarith)) (div_nonneg (by linarith) hP0.le))
end Formalism.MainNotions.AuxBlock8.Pf.G5
