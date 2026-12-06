-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.locThree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:15:37.6377+00:00
-- url     : https://prove2.me/submissions/c01ef2aa-2989-4034-8d06-dd471d567360

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_7f.hex_c7.Thm_PositivityTheory_ThKEnd_Cusp_colL_apply
import Theorems.hex_1f.hex_c5.Thm_PositivityTheory_ThKEnd_Cusp_colL_colL
import Theorems.hex_bb.hex_d6.Thm_PositivityTheory_ThKEnd_Cusp_colL_cont
import Theorems.hex_04.hex_a4.Thm_PositivityTheory_ThKEnd_Cusp_deadM
import Theorems.hex_bf.hex_a5.Thm_PositivityTheory_ThKEnd_Cusp_exists_ne_one
import Theorems.hex_94.hex_db.Thm_PositivityTheory_ThKEnd_Cusp_killsM
import Theorems.hex_87.hex_5a.Thm_PositivityTheory_ThKEnd_Cusp_kills_ne
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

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
theorem solution : LocThree := by
  intro k _ _ _ _ n d ψ hψ i₀ i₁ i₂ h01 h02 h12 ξ l hL hC hC' φ hφ
  obtain ⟨t, ht⟩ := exists_ne_one hψ
  refine killsM (l := l) (U := Set.univ) (fun Y₀ _ => ?_) φ hφ fun _ _ => trivial
  have s0 : (Pi.single i₁ t : Fin d → k) i₀ = 0 := Pi.single_eq_of_ne h01 _
  refine deadM (kills_ne hψ h01 h02 h12 hL hC hC') Y₀ (fun _ => 0) (fun _ => colL i₀ (Pi.single i₁ t))
    (fun _ => ?_) (fun v => ?_) (fun _ => ?_) (fun v => ?_) (fun v => ?_) (Eventually.of_forall fun Y hd => ?_)
  · simpa using continuousAt_const
  · exact colL_cont i₀ (ρ := fun _ => Pi.single i₁ t) continuousAt_const v
  · simp
  · exact colL_colL s0 v
  · simp
  refine ⟨fun _ => by simp, fun v => colL_colL s0 v, ?_, ψ t, ht, fun φ hφ => ?_⟩
  · have hx : ∀ a, Y a i₀ = 0 := congrFun (not_not.1 hd)
    ext a b
    simp [colL_apply, hx]
  · have e := hC φ hφ (Pi.single i₁ t) (by simpa using s0)
    rw [Pi.single_eq_same] at e
    simp only [LinearMap.zero_apply, add_zero]
    exact e
