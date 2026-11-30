-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.summable_if_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:25:19.778857+00:00
-- url     : https://prove2.me/submissions/72011590-2578-48a2-8795-879dcb8a37f9

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Theorems.hex_74.hex_bd.Thm_Formalism_MainNotions_AuxBlock8_Pf_summable_geo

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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (p y : ℝ) (hp : 2 ≤ p) (f : ℕ → ℝ) (Q : ℕ → Prop) [DecidablePred Q]
    (h0 : ∀ e, 0 ≤ f e) (h1 : ∀ e, f e ≤ y / p ^ e) : Summable (fun e => if Q e then f e else 0) := by
  refine Summable.of_nonneg_of_le (fun e => ?_) (fun e => ?_) (summable_geo p y hp)
  · split_ifs
    · exact h0 e
    · exact le_rfl
  · split_ifs
    · exact h1 e
    · exact le_trans (h0 e) (h1 e)
end Formalism.MainNotions.AuxBlock8.Pf
