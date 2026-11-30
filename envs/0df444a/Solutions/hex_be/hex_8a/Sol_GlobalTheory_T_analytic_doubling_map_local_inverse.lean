-- Prove2me | solution 1 for GlobalTheory.T.analytic_doubling_map_local_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:09.076533+00:00
-- url     : https://prove2.me/submissions/51d380c2-74ed-48c8-9f60-ab4121d0a086

import Mathlib
import Definitions.hex_9e.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticDoublingMapLocalInverse
import Mathlib
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticDoublingMapLocalInverseStatement
import Theorems.hex_ad.hex_0c.Thm_GlobalTheory_CompanionTheory_Metric_FamilyInverse_exists_analytic_family_inverse


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (b₀ : B) (d : B × V → V), AnalyticAt ℂ d (b₀, 0) → d (b₀, 0) = 0 → HasFDerivAt d ((2 : ℂ) • ContinuousLinearMap.snd ℂ B V) (b₀, 0) → ∃ h : B × V → V, AnalyticAt ℂ h (b₀, 0) ∧ h (b₀, 0) = 0 ∧ (∀ᶠ p : B × V in 𝓝 (b₀, 0), d (p.1, h p) = p.2) ∧ (∀ᶠ p : B × V in 𝓝 (b₀, 0), h (p.1, d p) = p.2) := by
  first | exact @GlobalTheory.CompanionTheory.Metric.FamilyInverse.exists_analytic_family_inverse | exact GlobalTheory.CompanionTheory.Metric.FamilyInverse.exists_analytic_family_inverse | (intros; apply GlobalTheory.CompanionTheory.Metric.FamilyInverse.exists_analytic_family_inverse <;> assumption)
end _root_.GlobalTheory.T
