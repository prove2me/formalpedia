-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.sb_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:09.489403+00:00
-- url     : https://prove2.me/submissions/cbb00454-0a88-469f-890a-d4f089c0a9a3

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_79.hex_c3.Thm_PositivityTheory_ThKEnd_Cusp_local_field_t2Space
import Theorems.hex_57.hex_f0.Thm_PositivityTheory_ThKEnd_Cusp_sb_comp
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
theorem solution {φ : Matrix (Fin n) (Fin d) k → ℂ} (hφ : φ ∈ SB _) (C : Matrix (Fin n) (Fin d) k →ₗ[k] Matrix (Fin n) (Fin d) k)
    (hc : Continuous C) (h : ∀ v, C (C v) = 0) : (fun y => φ (y + C y)) ∈ SB (Matrix (Fin n) (Fin d) k) := by
  haveI := local_field_t2Space k
  exact sb_comp hφ (f := fun y => y + C y) (g := fun y => y - C y) (by fun_prop) (by fun_prop) fun x => by simp [h]
