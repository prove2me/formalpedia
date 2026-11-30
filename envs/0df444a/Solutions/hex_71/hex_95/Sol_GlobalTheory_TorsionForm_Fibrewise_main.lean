-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:13.325385+00:00
-- url     : https://prove2.me/submissions/2543325a-1cd5-4f30-8178-cae078f3249a

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Definitions.hex_cf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibnizStatement
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommuteStatement
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancelStatement
import Definitions.hex_08.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVanishingLocalProductDecompositionStatement
import Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreement
import Theorems.hex_23.hex_79.Thm_GlobalTheory_TorsionForm_Fibrewise_L4
import Theorems.hex_25.hex_be.Thm_GlobalTheory_TorsionForm_Fibrewise_isOpen_cov
import Theorems.hex_46.hex_f7.Thm_GlobalTheory_TorsionForm_Fibrewise_superconn_sum
import Theorems.hex_ed.hex_ac.Thm_GlobalTheory_TorsionForm_Fibrewise_differentiableAt_smul_base
import Theorems.hex_34.hex_cf.Thm_GlobalTheory_TorsionForm_Fibrewise_superconn_sq_smul_base
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_FlatSmooth_isOpen_cov
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_contDiffOn_superconn_of_period
import Theorems.hex_89.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_superconn_congr
import Theorems.hex_9c.hex_74.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_isOpen_cov
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TorsionForm_superconn_add
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_TorsionForm_superconn_congr
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (s s' : Pt E g → Ext (n + n + g)) (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P) (hs : ContDiffOn ℝ ∞ s (cov B g)) (hs' : ContDiffOn ℝ ∞ s' (cov B g)) (b : E) (hb : b ∈ B) (hss : ∀ z, s (b, z) = s' (b, z)) (z : Fin g → ℂ) : superconn τ h β u (superconn τ h β u s) (b, z) = superconn τ h β u (superconn τ h β u s') (b, z) := by
  set P : Pt E g := (b, z) with hPdef
  have hO : IsOpen (cov B g) := isOpen_cov hτ.1
  have hP : P ∈ cov B g := ⟨hb, trivial⟩
  set r : Pt E g → Ext (n + n + g) := fun Q => s Q - s' Q with hrdef
  have hr : ContDiffOn ℝ ∞ r (cov B g) := hs.sub hs'
  have dAt : ∀ {f : Pt E g → Ext (n + n + g)}, ContDiffOn ℝ ∞ f (cov B g) → ∀ Q ∈ cov B g,
      DifferentiableAt ℝ f Q := fun hf Q hQ =>
    (hf.contDiffAt (hO.mem_nhds hQ)).differentiableAt (by simp)
  have sm : ∀ {f : Pt E g → Ext (n + n + g)}, ContDiffOn ℝ ∞ f (cov B g) →
      ContDiffOn ℝ ∞ (superconn τ h β u f) (cov B g) := fun hf =>
    GlobalTheory.T.contDiffOn_superconn_of_period B τ h β u _ hτ hh hpos hf
  have hsplit : s = fun Q => s' Q + r Q := by funext Q; simp [hrdef]
  have eB : superconn τ h β u s =ᶠ[𝓝 P] fun Q => superconn τ h β u s' Q + superconn τ h β u r Q := by
    filter_upwards [hO.mem_nhds hP] with Q hQ
    rw [hsplit]
    exact superconn_add τ h β u (dAt hs' Q hQ) (dAt hr Q hQ)
  have e2 := superconn_add τ h β u (P := P) (dAt (sm hs') P hP) (dAt (sm hr) P hP)
  beta_reduce at e2
  rw [superconn_congr τ h β u eB, e2]
  suffices H : superconn τ h β u (superconn τ h β u r) P = 0 by rw [H, add_zero]
  obtain ⟨N, ψ, q, hψ, hψb, hq, hrq⟩ := L4 B r hτ.1 hr b hb (fun z => by simp [hrdef, hss]) z
  have eBr : superconn τ h β u r =ᶠ[𝓝 P] superconn τ h β u (fun Q => ∑ k, ψ k Q.1 • q k Q) := by
    filter_upwards [hrq.eventuallyEq_nhds] with Q hQ
    exact superconn_congr τ h β u hQ
  have dk : ∀ k Q, DifferentiableAt ℝ (fun Q => ψ k Q.1 • q k Q) Q := fun k Q =>
    differentiableAt_smul_base ((hψ k).differentiable (by simp) _) ((hq k).differentiable (by simp) _)
  have eS : superconn τ h β u (fun Q => ∑ k, ψ k Q.1 • q k Q) =
      fun Q => ∑ k, superconn τ h β u (fun Q => ψ k Q.1 • q k Q) Q := by
    funext Q
    exact superconn_sum τ h β u Finset.univ (fun k Q => ψ k Q.1 • q k Q) Q fun k _ => dk k Q
  have ck : ∀ k, ContDiff ℝ ∞ (fun Q : Pt E g => ψ k Q.1 • q k Q) := fun k =>
    ((hψ k).comp contDiff_fst).smul (hq k)
  rw [superconn_congr τ h β u eBr, eS, superconn_sum τ h β u Finset.univ
    (fun k => superconn τ h β u (fun Q => ψ k Q.1 • q k Q)) P fun k _ =>
    dAt (sm (ck k).contDiffOn) P hP]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [superconn_sq_smul_base τ h β u (ψ k) (q k) hτ hh hpos (hψ k) (hq k).contDiffOn hP]
  simp [hPdef, hψb k]
end GlobalTheory.TorsionForm.Fibrewise
