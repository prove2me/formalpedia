-- Prove2me | solution 2 for PositivityTheory.ThKEnd.Cusp.locSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:35.311746+00:00
-- url     : https://prove2.me/submissions/d71b927c-e27a-46a6-9094-6a95d335619e

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_25.hex_72.Thm_PositivityTheory_ThKEnd_Cusp_kills_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
variable {ψ : AddChar k ℂ} {i₀ i₁ i₂ : Fin d} {ξ : kˣ →* ℂˣ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution : LocSupp := fun _ _ _ _ _ _ _ _ hψ _ _ _ _ _ hL hC φ hφ h =>
  kills_indep hψ hL hC φ hφ fun y hy => by
    by_contra e
    exact hy (h y e)
end PositivityTheory.ThKEnd.Cusp
