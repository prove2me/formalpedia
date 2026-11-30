-- Prove2me | solution 1 for AnalyticReference.An.H.pcongr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:08:49.724846+00:00
-- url     : https://prove2.me/submissions/c10ac735-f293-485d-8bef-8df2cde0e1ab

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm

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
theorem _root_.solution (hf : PshAt0 f) (h : g =ᶠ[𝓝 0] f) : PshAt0 g := by
  refine ⟨hf.1.congr_of_eventuallyEq h, fun w => ?_⟩
  have e : fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ f) 0 := h.fderiv.fderiv_eq
  have e2 : levi g 0 w = levi f 0 w := by
    unfold levi
    rw [e]
  rw [e2]
  exact hf.2 w
end AnalyticReference.An.H
