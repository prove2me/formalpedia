-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Loj.analyticAt_iterate_dirDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:11.192058+00:00
-- url     : https://prove2.me/submissions/887cf5fd-044c-4177-8142-29849477f01a

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
import Theorems.hex_0e.hex_8b.Thm_GlobalTheory_CompanionTheory_Loj_analyticAt_dirDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.CompanionTheory.Loj
theorem _root_.solution (v : E) {h : E → ℂ} {y : E} (hh : AnalyticAt ℂ h y) (k : ℕ) :
    AnalyticAt ℂ ((dirDeriv v)^[k] h) y := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_dirDeriv v ih
end GlobalTheory.CompanionTheory.Loj
