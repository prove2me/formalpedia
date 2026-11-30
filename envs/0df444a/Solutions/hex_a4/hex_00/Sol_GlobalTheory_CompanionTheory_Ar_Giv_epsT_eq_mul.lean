-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.epsT_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:32.802715+00:00
-- url     : https://prove2.me/submissions/a34af4f1-65f5-4024-8ef9-c0ab44802fab

import Mathlib
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (C t : ℝ) :
    epsT C t = C * (Real.log (Real.log (1 / t)) / Real.log (1 / t)) := by
  rw [epsT, mul_div_assoc]
end GlobalTheory.CompanionTheory.Ar.Giv
