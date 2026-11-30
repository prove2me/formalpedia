-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.prime_sum_facts_of_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:58.176519+00:00
-- url     : https://prove2.me/submissions/2841b280-988d-4e34-a2fa-eb692314f460

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_7a.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NinthBoundArithB
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
import Theorems.hex_c3.hex_10.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_logx_nonneg
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0e.hex_c0.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_one_le_X__260d2170514e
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution {D : D7} {L : SizeData₂ D} {K : Consts} {C bo : ℝ} (hC : 0 ≤ C) (N : Nu.NumG5' D L K (40 * C) bo) :
    PrimeSumNumericFacts D L K C bo := by
  have hx := sc_x_pos L.sc
  have e1 : c1 L (40 * C) = 40 * c1 L C := by unfold c1; ring
  have e1' : cfl D L.sc (40 * C) = 40 * cfl D L.sc C := by unfold cfl; ring
  have e2 : c2 L (40 * C) = 40 * c2 L C := by unfold c2; ring
  have e4 : c4 K L (40 * C) = 40 * c4 K L C := by unfold c4; ring
  have e3 : c3 L C bo ≤ c3 L (40 * C) bo := by
    unfold c3
    have h0 : 0 ≤ L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 :=
      div_nonneg (mul_nonneg (sc_w''_nonneg _ _) (logx_nonneg _)) (sc_delta1_pos _).le
    have h1 : C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 = C * (L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1) := by
      ring
    have h2 : 40 * C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 =
        40 * (C * (L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1)) := by ring
    rw [h1, h2]
    have := mul_nonneg hC h0
    linarith
  have n1 := N.n1
  have n1' := N.n1'
  have n2 := N.n2
  have n4 := N.n4
  rw [e1] at n1
  rw [e1'] at n1'
  rw [e2] at n2
  rw [e4] at n4
  have hl4X : 0 ≤ Real.log 4 * L.sc.X' :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (le_trans zero_le_one (one_le_X' L.sc))
  refine ⟨N.one_le_card_tops, by linarith, by linarith, by linarith,
    le_trans (mul_le_mul_of_nonneg_left e3 hl4X) N.n3, ?_, N.n5, N.n7, N.n9⟩
  unfold lX
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
