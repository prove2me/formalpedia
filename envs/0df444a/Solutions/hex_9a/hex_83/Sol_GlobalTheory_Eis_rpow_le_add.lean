-- Prove2me | solution 1 for GlobalTheory.Eis.rpow_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:31:37.062674+00:00
-- url     : https://prove2.me/submissions/1960723e-52c6-40ee-84b8-f7d905353386

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal
open Filter Topology Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
namespace GlobalTheory.Eis
theorem _root_.solution {x a b t : ℝ} (hx : 0 < x) (h1 : a ≤ t) (h2 : t ≤ b) : x ^ t ≤ x ^ a + x ^ b := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h h1).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h h2).trans (le_add_of_nonneg_left (by positivity))
end GlobalTheory.Eis
