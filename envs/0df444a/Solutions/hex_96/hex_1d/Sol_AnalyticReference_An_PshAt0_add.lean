-- Prove2me | solution 1 for AnalyticReference.An.PshAt0.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:20:14.15213+00:00
-- url     : https://prove2.me/submissions/d61fd29e-c2c8-4431-919d-04da889949fc

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_f4.hex_21.Thm_AnalyticReference_An_H_padd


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
namespace PshAt0
theorem _root_.solution (hf : PshAt0 f) (hg : PshAt0 g) : PshAt0 fun t => f t + g t :=
  H.padd hf hg
end PshAt0
end AnalyticReference.An
