-- Prove2me | solution 2 for PositivityTheory.ThKEnd.Cusp.kills_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:45.309347+00:00
-- url     : https://prove2.me/submissions/c02ca108-55d8-4c83-b3be-362b008d7a7c

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Theorems.hex_e2.hex_69.Thm_PositivityTheory_ThKEnd_Cusp_cosI_of_not
import Theorems.hex_41.hex_8d.Thm_PositivityTheory_ThKEnd_Cusp_cosI_mem
import Theorems.hex_42.hex_ba.Thm_PositivityTheory_ThKEnd_Cusp_scl_open
import Theorems.hex_f8.hex_d1.Thm_PositivityTheory_ThKEnd_Cusp_scl_compact
import Theorems.hex_ff.hex_33.Thm_PositivityTheory_ThKEnd_Cusp_small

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]
variable [NeBot (𝓝[≠] (0 : k))]
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution (k : Type) [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V] [NeBot (𝓝[≠] (0 : k))] {Λ : AddSubgroup V} (ho : IsOpen (Λ : Set V)) (hc : IsCompact (Λ : Set V)) (l : (V → ℂ) →ₗ[ℂ] ℂ) {U : Set V}
    (h : ∀ Y₀ ∈ U, ∃ Ω ∈ 𝓝 Y₀, Kills l Ω) : Kills l U := fun φ hφ hU =>
  small (k := k) ho hc l hφ fun Y₀ hY => by
    obtain ⟨Ω, hΩ, hh⟩ := h Y₀ (hU _ hY)
    refine ⟨Ω, hΩ, fun a ha x hx => hh _ (cosI_mem (scl_open ho a) (scl_compact hc ha) x) fun y hy => ?_⟩
    have := hx (y - x) (by by_contra e; exact hy (cosI_of_not e))
    rwa [add_sub_cancel] at this
end PositivityTheory.ThKEnd.Cusp
