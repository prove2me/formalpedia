-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.kills_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:21.895709+00:00
-- url     : https://prove2.me/submissions/473ea297-7fad-4a9a-8966-2aa7110f75d0

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_7f.hex_c7.Thm_PositivityTheory_ThKEnd_Cusp_colL_apply
import Theorems.hex_1f.hex_c5.Thm_PositivityTheory_ThKEnd_Cusp_colL_colL
import Theorems.hex_bb.hex_d6.Thm_PositivityTheory_ThKEnd_Cusp_colL_cont
import Theorems.hex_04.hex_a4.Thm_PositivityTheory_ThKEnd_Cusp_deadM
import Theorems.hex_bf.hex_a5.Thm_PositivityTheory_ThKEnd_Cusp_exists_ne_one
import Theorems.hex_94.hex_db.Thm_PositivityTheory_ThKEnd_Cusp_killsM
import Theorems.hex_25.hex_72.Thm_PositivityTheory_ThKEnd_Cusp_kills_indep
import Theorems.hex_56.hex_b8.Thm_PositivityTheory_ThKEnd_Cusp_sb_sq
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
theorem solution (hψ : ψ ≠ 1) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hL : LeftLaw ξ l) (hC : ColLaw ψ {i₀} i₀ i₁ l)
    (hC' : ColLaw ψ {i₀, i₁} i₁ i₂ l) : Kills l {Y | (fun a => Y a i₀) ≠ 0} := by
  obtain ⟨t, ht⟩ := exists_ne_one hψ
  refine killsM fun Y₀ hY => ?_
  obtain ⟨a₀, ha⟩ : ∃ a, Y₀ a i₀ ≠ 0 := Function.ne_iff.1 hY
  have cc : Continuous fun Y : Matrix (Fin n) (Fin d) k => Y a₀ i₀ := by fun_prop
  let ρ : Matrix (Fin n) (Fin d) k → Fin d → k := fun Y => Pi.single i₂ (-t * (Y a₀ i₁ * (Y a₀ i₀)⁻¹))
  have cρ : ContinuousAt ρ Y₀ :=
    ContinuousAt.comp (g := fun x : k => (Pi.single i₂ x : Fin d → k)) (continuous_single i₂).continuousAt
      (continuousAt_const.mul ((show Continuous fun Y : Matrix (Fin n) (Fin d) k => Y a₀ i₁ by fun_prop).continuousAt.mul
        (cc.continuousAt.inv₀ ha)))
  have s0 : ∀ x : k, (Pi.single i₂ x : Fin d → k) i₀ = 0 := fun x => Pi.single_eq_of_ne h02 _
  have s1 : ∀ x : k, (Pi.single i₂ x : Fin d → k) i₁ = 0 := fun x => Pi.single_eq_of_ne h12 _
  refine deadM (kills_indep hψ hL hC) Y₀ (fun _ => colL i₁ (Pi.single i₂ t)) (fun Y => colL i₀ (ρ Y))
    (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) ?_
  · exact colL_cont i₁ (ρ := fun _ => Pi.single i₂ t) continuousAt_const v
  · exact colL_cont i₀ (ρ := ρ) cρ v
  · exact colL_colL (s1 _) v
  · exact colL_colL (s0 _) v
  · exact (colL_colL (s1 _) v).trans (colL_colL (s0 _) v).symm
  filter_upwards [cc.continuousAt.eventually_ne ha] with Y hY
  refine fun hd => ⟨colL_colL (s1 _), colL_colL (s0 _), ?_, ψ t, ht, fun φ hφ => ?_⟩
  · have hx : (fun a => Y a i₀) ≠ 0 := fun e => hY (congrFun e a₀)
    obtain ⟨s, hs⟩ : ∃ s : k, s • (fun a => Y a i₀) = fun a => Y a i₁ := by
      by_contra e
      push Not at e
      exact hd ((LinearIndependent.pair_iff' hx).2 e)
    have hs' : ∀ a, Y a i₁ = s * Y a i₀ := fun a => (congrFun hs a).symm
    ext a b
    simp only [Matrix.add_apply, colL_apply, ρ, s1, hs', Pi.single_apply]
    split_ifs
    · field_simp
      ring
    · simp
  · have e1 := hC' φ hφ (Pi.single i₂ t) (by rintro s (rfl | rfl); exacts [s0 _, s1 _])
    have e2 := hC _ (sb_sq hφ (colL i₁ (Pi.single i₂ t)) (continuous_matrix fun a b =>
      show Continuous fun Y : Matrix (Fin n) (Fin d) k => Y a i₁ * (Pi.single i₂ t : Fin d → k) b by fun_prop) (colL_colL (s1 _))) (ρ Y) (by simpa using s0 _)
    rw [show ρ Y i₁ = 0 from s1 _, AddChar.map_zero_eq_one, one_mul] at e2
    rw [Pi.single_eq_same] at e1
    exact e2.trans e1
