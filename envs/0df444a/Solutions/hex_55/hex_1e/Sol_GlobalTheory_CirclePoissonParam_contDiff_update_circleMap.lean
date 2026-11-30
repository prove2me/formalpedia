-- Prove2me | solution 1 for GlobalTheory.CirclePoissonParam.contDiff_update_circleMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:58.30332+00:00
-- url     : https://prove2.me/submissions/6c39d5ba-9700-4ca0-97b3-96ef46959b3b

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_da.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoissonIntegralSmoothOffAxes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff Convolution
noncomputable section
open GlobalTheory GlobalTheory.CirclePoissonParam
open Real
namespace GlobalTheory.CirclePoissonParam
theorem _root_.solution {e : ℕ} (i : Fin e) (r : ℝ) :
    ContDiff ℝ ∞ (fun q : (Fin e → ℂ) × ℝ => Function.update q.1 i (circleMap 0 r q.2)) := by
  refine contDiff_pi.2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact (contDiff_circleMap 0 r).comp contDiff_snd
  · simp only [Function.update_of_ne hj]
    exact (contDiff_apply ℝ ℂ j).comp contDiff_fst
end GlobalTheory.CirclePoissonParam
