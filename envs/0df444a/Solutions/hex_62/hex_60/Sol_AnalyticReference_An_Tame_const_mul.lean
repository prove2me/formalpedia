-- Prove2me | solution 1 for AnalyticReference.An.Tame.const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:45.691167+00:00
-- url     : https://prove2.me/submissions/87434a9b-d014-457f-a084-010fa4f5ac1a

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_75.hex_ce.Thm_AnalyticReference_An_H_const_mul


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
namespace Tame
theorem _root_.solution (c : ℝ) (hf : Tame a f) : Tame a fun t => c * f t :=
  H.const_mul c hf
end Tame
end AnalyticReference.An
