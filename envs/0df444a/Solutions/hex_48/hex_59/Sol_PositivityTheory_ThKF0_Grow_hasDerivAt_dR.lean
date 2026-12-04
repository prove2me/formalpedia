-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.hasDerivAt_dR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:27:05.156481+00:00
-- url     : https://prove2.me/submissions/5d5d5002-8f3c-4a11-ab1f-3eec9ea7a519

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c0.hex_0c.Thm_PositivityTheory_ThKF0_Grow_schr_emb
import Theorems.hex_5e.hex_95.Thm_PositivityTheory_ThKF0_Grow_hasDerivAt_pure
import Theorems.hex_81.hex_af.Thm_PositivityTheory_ThKF0_Grow_schr_add
import Theorems.hex_af.hex_08.Thm_PositivityTheory_ThKF0_Grow_schr_smul
import Theorems.hex_0e.hex_d7.Thm_PositivityTheory_ThKF0_Grow_hasDerivAt_lineFn
import Theorems.hex_1e.hex_f6.Thm_PositivityTheory_ThKF0_Grow_dS_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (w : V F κ × V F κ) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ)
    (x : κ → AF F) : HasDerivAt (fun t : ℝ => schr ψ (emb (t • w)) Φ x) (dR ψ w Φ x) 0 := by
  have hder : ∀ (f : SInf F κ) (g : (κ → Af F) → ℂ) (x : κ → AF F),
      HasDerivAt (fun t : ℝ => schr ψ (emb (t • w)) (pureA F f g) x) (pureA F (dS w f) g x) 0 := by
    intro f g x
    simp only [schr_emb hψ]
    refine ((hasDerivAt_lineFn f w.1 (linForm w.2) (qc w) (fun i => evI F (x i)) 0).mul_const _).congr_deriv ?_
    change _ = dS w f (fun i => evI F (x i)) * _
    rw [dS_apply, lineD]
    simp
    left; ring
  have hexd : ∀ Φ : (κ → AF F) → ℂ, Φ ∈ schA F κ →
      ∃ Φ' ∈ schA F κ, ∀ x, HasDerivAt (fun t : ℝ => schr ψ (emb (t • w)) Φ x) (Φ' x) 0 := by
    intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, g, hg, rfl⟩ := hx
      exact ⟨_, Submodule.subset_span ⟨dS w f, g, hg, rfl⟩, hder f g⟩
    | zero => exact ⟨0, zero_mem _, fun x => by simpa [schr] using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩
    | add a b _ _ h h' =>
      obtain ⟨a', ha, h⟩ := h
      obtain ⟨b', hb, h'⟩ := h'
      exact ⟨a' + b', add_mem ha hb, fun x => by simp only [schr_add]; exact (h x).fun_add (h' x)⟩
    | smul c a _ h =>
      obtain ⟨a', ha, h⟩ := h
      exact ⟨c • a', Submodule.smul_mem _ c ha, fun x => by simp only [schr_smul]; exact (h x).const_mul c⟩
  obtain ⟨_, _, h⟩ := hexd Φ hΦ
  exact (h x).differentiableAt.hasDerivAt
