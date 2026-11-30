-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.second_bound_arith_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:26:43.420847+00:00
-- url     : https://prove2.me/submissions/f9fc0149-f228-4eaa-8581-8ace69e865a4

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData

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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (g k W x b' X' b : ℝ) (hg : g ≤ x / 2) (hx : 0 < x) (hkW : 0 ≤ k ^ 2 * W) (hb' : 0 ≤ b')
    (h : k ^ 2 * W * x * x ≤ X') (hX : b' * X' = x * b) : g * (k ^ 2 * W) * b' ≤ b / 2 := by
  have hAb : 0 ≤ k ^ 2 * W * b' := mul_nonneg hkW hb'
  have h1 : k ^ 2 * W * x * x * b' ≤ X' * b' := mul_le_mul_of_nonneg_right h hb'
  have h2 : k ^ 2 * W * x * b' ≤ b := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc hx]
  nlinarith [mul_le_mul_of_nonneg_right hg hAb]
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
