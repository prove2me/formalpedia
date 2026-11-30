-- Prove2me | solution 1 for AnalyticReference.An.pshAt0_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:27:00.277821+00:00
-- url     : https://prove2.me/submissions/a99b215d-0441-42b1-8ec4-f0fb5194a023

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_55.hex_fc.Thm_AnalyticReference_An_H_plog_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An
theorem _root_.solution (c d : ℝ) {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 ≠ 0) :
    PshAt0 fun t => c * Real.log ‖F t‖ + d :=
  H.plog_norm c d hF h0
end AnalyticReference.An
