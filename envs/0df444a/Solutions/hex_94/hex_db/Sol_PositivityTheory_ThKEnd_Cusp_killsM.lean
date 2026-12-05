-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.killsM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:30:45.198548+00:00
-- url     : https://prove2.me/submissions/18be5fb6-0267-49b4-8b23-88e86a1c0869

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_7b.hex_f2.Thm_PositivityTheory_ThKEnd_Cusp_intM_compact
import Theorems.hex_d3.hex_df.Thm_PositivityTheory_ThKEnd_Cusp_intM_open
import Theorems.hex_a6.hex_d3.Thm_PositivityTheory_ThKEnd_Cusp_kills_of_local
import Theorems.hex_f9.hex_3f.Thm_PositivityTheory_ThKEnd_Cusp_loc_neBot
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
theorem solution {U : Set (Matrix (Fin n) (Fin d) k)} (h : ∀ Y₀ ∈ U, ∃ Ω ∈ 𝓝 Y₀, Kills l Ω) : Kills l U := by
  haveI := loc_neBot k
  exact kills_of_local (V := Matrix (Fin n) (Fin d) k) k (Λ := intM k n d) (intM_open (k := k) (n := n) (d := d))
    (intM_compact (k := k) (n := n) (d := d)) l h
