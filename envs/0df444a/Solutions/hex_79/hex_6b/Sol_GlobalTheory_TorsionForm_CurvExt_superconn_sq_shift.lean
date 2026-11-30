-- Prove2me | solution 1 for GlobalTheory.TorsionForm.CurvExt.superconn_sq_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:11:56.009304+00:00
-- url     : https://prove2.me/submissions/cbf61f56-7b75-4477-9bcf-b8bd9976ab21

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_ea.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecompositionStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibnizStatement
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction
import Theorems.hex_d4.hex_71.Thm_GlobalTheory_TorsionForm_CurvExt_two_le_infty
import Theorems.hex_5e.hex_bb.Thm_GlobalTheory_TorsionForm_CurvExt_superconn_sum
import Theorems.hex_09.hex_5f.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_baseD
import Theorems.hex_01.hex_3e.Thm_GlobalTheory_TorsionForm_CurvExt_superconn_baseD
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_6a.hex_a2.Thm_GlobalTheory_T_smooth_difference_period_decomposition
import Theorems.hex_26.hex_4f.Thm_GlobalTheory_T_superconn_base_smul_leibniz
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TorsionForm_superconn_add
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_TorsionForm_superconn_congr
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
import Theorems.hex_d7.hex_59.Thm_P2M_GlobalTheory_T_contDiffOn_superconn__e82ed67eadfd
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.CurvExt
namespace GlobalTheory.TorsionForm.CurvExt
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ →
    ∀ {h : Pt E g → ℝ}, ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) →
    ∀ (β : Fin n → E) (u : ℝ) {ψ : E → Fin g → ℂ}, ContDiffOn ℝ ∞ ψ B → ∀ {b : E}, b ∈ B →
    ∀ {f : (Fin g → ℂ) → Ext (n + n + g)}, ContDiff ℝ ∞ f → ∀ (z : Fin g → ℂ),
    superconn τ h β u (superconn τ h β u fun P => f (P.2 + ψ P.1)) (b, z) =
      superconn τ h β u (superconn τ h β u fun P => f (P.2 + ψ b)) (b, z) := by
  intro E _ _ g n _ B τ hτ h hh hpos β u ψ hψ b hb f hf z
  have hU : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hP0 : ((b, z) : Pt E g) ∈ cov B g := Set.mk_mem_prod hb (Set.mem_univ z)
  obtain ⟨φ, σ, hk, hdec⟩ := GlobalTheory.T.smooth_difference_period_decomposition (n := n) hτ.1 hψ hb hf
  have hφb : ∀ k, φ k b = 0 := fun k => (hk k).2.1
  have hφ2 : ∀ k, ContDiffAt ℝ 2 (φ k) b := fun k =>
    ((hk k).1.contDiffAt (hτ.1.mem_nhds hb)).of_le two_le_infty
  have hφd : ∀ k, ∀ b' ∈ B, DifferentiableAt ℝ (φ k) b' := fun k b' hb' =>
    ((hk k).1.contDiffAt (hτ.1.mem_nhds hb')).differentiableAt (by simp)
  have hσd : ∀ k, ∀ P ∈ cov B g, DifferentiableAt ℝ (σ k) P := fun k P hP =>
    ((hk k).2.2.contDiffAt (hU.mem_nhds hP)).differentiableAt (by simp)
  have hsb : ContDiff ℝ ∞ (fun P : Pt E g => f (P.2 + ψ b)) := hf.comp (contDiff_snd.add contDiff_const)
  have hSσ : ∀ k, DifferentiableAt ℝ (superconn τ h β u (σ k)) (b, z) := fun k =>
    ((GlobalTheory.T.contDiffOn_superconn' hτ hh hpos β u (hk k).2.2).contDiffAt (hU.mem_nhds hP0)).differentiableAt (by simp)
  have hSsb : DifferentiableAt ℝ (superconn τ h β u fun P => f (P.2 + ψ b)) (b, z) :=
    ((GlobalTheory.T.contDiffOn_superconn' hτ hh hpos β u hsb.contDiffOn).contDiffAt (hU.mem_nhds hP0)).differentiableAt
      (by simp)
  have inner : ∀ P ∈ cov B g, superconn τ h β u (fun P => f (P.2 + ψ P.1)) P =
      superconn τ h β u (fun P => f (P.2 + ψ b)) P +
        ∑ k, (φ k P.1 • superconn τ h β u (σ k) P + baseD β (φ k) P.1 (σ k P)) := by
    intro P hP
    have e : (fun P : Pt E g => f (P.2 + ψ P.1)) =ᶠ[𝓝 P]
        fun Q => f (Q.2 + ψ b) + ∑ k, φ k Q.1 • σ k Q :=
      Filter.eventually_of_mem (hU.mem_nhds hP) fun Q hQ => by
        show f (Q.2 + ψ Q.1) = f (Q.2 + ψ b) + _
        rw [← hdec Q hQ]; abel
    rw [superconn_congr τ h β u e,
      superconn_add τ h β u (s₁ := fun Q => f (Q.2 + ψ b)) (s₂ := fun Q => ∑ k, φ k Q.1 • σ k Q)
        (hsb.differentiable (by simp) P)
        (DifferentiableAt.fun_sum fun k _ =>
          ((hφd k P.1 hP.1).comp P differentiableAt_fst).smul (hσd k P hP)),
      superconn_sum τ h β u _ (F := fun k Q => φ k Q.1 • σ k Q)
        (fun k _ => ((hφd k P.1 hP.1).comp P differentiableAt_fst).smul (hσd k P hP))]
    congr 1
    exact Finset.sum_congr rfl fun k _ => GlobalTheory.T.superconn_base_smul_leibniz τ h β u (hφd k P.1 hP.1) (hσd k P hP)
  have d1 : ∀ k, DifferentiableAt ℝ (fun Q : Pt E g => φ k Q.1 • superconn τ h β u (σ k) Q) (b, z) :=
    fun k => ((hφd k b hb).comp (b, z) differentiableAt_fst :
      DifferentiableAt ℝ (fun Q : Pt E g => φ k Q.1) (b, z)).smul (hSσ k)
  have d2 : ∀ k, DifferentiableAt ℝ (fun Q : Pt E g => baseD β (φ k) Q.1 (σ k Q)) (b, z) :=
    fun k => differentiableAt_baseD β (hφ2 k) (hσd k _ hP0)
  have e2 : superconn τ h β u (fun P => f (P.2 + ψ P.1)) =ᶠ[𝓝 ((b, z) : Pt E g)]
      fun Q => superconn τ h β u (fun P => f (P.2 + ψ b)) Q +
        ∑ k, (φ k Q.1 • superconn τ h β u (σ k) Q + baseD β (φ k) Q.1 (σ k Q)) :=
    Filter.eventually_of_mem (hU.mem_nhds hP0) inner
  rw [superconn_congr τ h β u e2,
    superconn_add τ h β u (s₁ := superconn τ h β u fun P => f (P.2 + ψ b))
      (s₂ := fun Q => ∑ k, (φ k Q.1 • superconn τ h β u (σ k) Q + baseD β (φ k) Q.1 (σ k Q)))
      hSsb (DifferentiableAt.fun_sum fun k _ => (d1 k).add (d2 k)),
    superconn_sum τ h β u _
      (F := fun k Q => φ k Q.1 • superconn τ h β u (σ k) Q + baseD β (φ k) Q.1 (σ k Q))
      (fun k _ => (d1 k).add (d2 k))]
  rw [Finset.sum_eq_zero fun k _ => ?_, add_zero]
  rw [superconn_add τ h β u (s₁ := fun Q => φ k Q.1 • superconn τ h β u (σ k) Q)
      (s₂ := fun Q => baseD β (φ k) Q.1 (σ k Q)) (d1 k) (d2 k),
    GlobalTheory.T.superconn_base_smul_leibniz τ h β u (hφd k b hb) (hSσ k),
    superconn_baseD τ h β u (hφ2 k) (hσd k _ hP0)]
  simp [hφb k]
end GlobalTheory.TorsionForm.CurvExt
