-- Prove2me | solution 1 for AnalyticReference.An.H.contDiffAt_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:11:30.125788+00:00
-- url     : https://prove2.me/submissions/42e574b9-26d4-492e-a27c-a14ca42c90b6

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution {F : (Fin n → ℂ) → ℂ} {t : Fin n → ℂ} (hF : AnalyticAt ℂ F t) (h0 : F t ≠ 0)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun t => Real.log ‖F t‖) t := by
  have hF' : ContDiffAt ℝ m F t := (hF.contDiffAt).restrict_scalars ℝ
  have hn : ContDiffAt ℝ m (fun t => ‖F t‖) t := (contDiffAt_norm ℝ h0).comp t hF'
  exact hn.log (norm_ne_zero_iff.mpr h0)
end AnalyticReference.An.H
