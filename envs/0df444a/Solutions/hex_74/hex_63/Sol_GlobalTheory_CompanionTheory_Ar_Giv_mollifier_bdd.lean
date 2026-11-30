-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.mollifier_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:40:27.272661+00:00
-- url     : https://prove2.me/submissions/fe9a9758-da31-4f11-a981-326fac1fdf6b

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_4c.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMollifierLowerBound
import Definitions.hex_7e.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBound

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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {D : ℕ} (ρ : ReciprocityTheory.AnForm.A.Mollifier D) : ∃ b : ℝ, ∀ w, ρ.toFun w ≤ b := by
  have hcs : HasCompactSupport ρ.toFun := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin D → ℂ) 1) ?_
    exact ρ.support_subset.trans ball_subset_closedBall
  obtain ⟨b, hb⟩ := ρ.contDiff.continuous.bounded_above_of_compact_support hcs
  exact ⟨b, fun w => (le_abs_self _).trans (hb w)⟩
end GlobalTheory.CompanionTheory.Ar.Giv
