-- Prove2me | solution 1 for Formalism.L2.DIV.embedding_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:56:49.204433+00:00
-- url     : https://prove2.me/submissions/3d3ae797-e2a5-4b80-96e8-f4658b0861eb

import Definitions.hex_c0.hex_be.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_Statement
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one
import Theorems.hex_ba.hex_30.Thm_Formalism_DworkPowerSeriesWeights_norm_l_pos
import Theorems.hex_60.hex_f7.Thm_Formalism_EigenvalueLevelCeiling_ramBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds
namespace Formalism.L2.DIV
theorem _root_.solution : EmbLower := by
  intro K _ _ _ w l _ ι hι a s ha h
  have h0 := norm_l_pos l
  have h1 := norm_l_lt_one l
  rw [hι a ha, Real.rpow_le_rpow_left_iff_of_base_lt_one h0 h1] at h
  have hr : (1 : ℤ) ≤ ramw w := (Formalism.EigenvalueLevelCeiling.ramBasic K w).2.1
  have hr' : (0 : ℝ) < (ramw w : ℝ) := by
    have : (0 : ℤ) < ramw w := by omega
    exact_mod_cast this
  rw [le_div_iff₀ hr'] at h
  linarith
end Formalism.L2.DIV
