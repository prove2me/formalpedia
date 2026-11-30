-- Prove2me | solution 1 for GlobalTheory.CoordDivision.seg_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:59:53.495942+00:00
-- url     : https://prove2.me/submissions/a3e3a120-25a0-47d6-bd04-1474f5ddb9a6

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology Interval
open Filter Metric Set
open GlobalTheory GlobalTheory.CoordDivision
namespace GlobalTheory.CoordDivision
theorem _root_.solution {e : ℕ} (k : Fin e) (t : ℝ) (z : Fin e → ℂ) (i : Fin e) :
    seg k t z i = if i = k then (t : ℂ) * z k else z i := by
  by_cases hi : i = k
  · subst hi; simp [seg]; ring
  · simp [seg, hi, Pi.single_apply]
end GlobalTheory.CoordDivision
