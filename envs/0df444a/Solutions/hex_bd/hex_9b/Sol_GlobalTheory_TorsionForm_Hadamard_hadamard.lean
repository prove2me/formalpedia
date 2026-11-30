-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Hadamard.hadamard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:42.055363+00:00
-- url     : https://prove2.me/submissions/92ea5fbc-94d8-4129-8d4e-b2aad5c6bbda

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
import Theorems.hex_a3.hex_e9.Thm_GlobalTheory_TorsionForm_Hadamard_contDiff_meanD
import Theorems.hex_e6.hex_2f.Thm_GlobalTheory_TorsionForm_Hadamard_sub_eq_meanD
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_TorsionForm_Hadamard_eq_sum_single
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm MeasureTheory
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Hadamard
namespace GlobalTheory.TorsionForm.Hadamard
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E] {B : Set E}, IsOpen B → ∀ {ψ : E → Fin g → ℂ}, ContDiffOn ℝ ∞ ψ B → ∀ {b : E}, b ∈ B → ∀ {m : ℕ} {f : (Fin g → ℂ) → Ext m}, ContDiff ℝ ∞ f → ∃ (φ : Fin g ⊕ Fin g → E → ℂ) (σ : Fin g ⊕ Fin g → Pt E g → Ext m), (∀ k, ContDiffOn ℝ ∞ (φ k) B ∧ φ k b = 0 ∧ ContDiffOn ℝ ∞ (σ k) (cov B g)) ∧ ∀ P ∈ cov B g, f (P.2 + ψ P.1) - f (P.2 + ψ b) = ∑ k, φ k P.1 • σ k P := by
  intro E _ _ g n _ B _ ψ hψ b _ m f hf
  have hM := contDiff_meanD hf
  have hδ : ContDiffOn ℝ ∞ (fun b' => ψ b' - ψ b) B := hψ.sub contDiffOn_const
  have hδa : ∀ a, ContDiffOn ℝ ∞ (fun b' => (ψ b' - ψ b) a) B := fun a => contDiffOn_pi.1 hδ a
  have hS : ContDiffOn ℝ ∞ (fun P : Pt E g => meanD f (P.2 + ψ b, ψ P.1 - ψ b)) (cov B g) :=
    hM.comp_contDiffOn ((contDiff_snd.contDiffOn.add contDiffOn_const).prodMk
      (hδ.comp contDiff_fst.contDiffOn fun P hP => hP.1))
  refine ⟨Sum.elim (fun a b' => (((ψ b' - ψ b) a).re : ℂ)) (fun a b' => (((ψ b' - ψ b) a).im : ℂ)),
    Sum.elim (fun a P => meanD f (P.2 + ψ b, ψ P.1 - ψ b) (Pi.single a 1))
      (fun a P => meanD f (P.2 + ψ b, ψ P.1 - ψ b) (Pi.single a Complex.I)), ?_, ?_⟩
  · rintro (a | a)
    · refine ⟨?_, by simp, hS.clm_apply contDiffOn_const⟩
      exact (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).comp_contDiffOn (hδa a)
    · refine ⟨?_, by simp, hS.clm_apply contDiffOn_const⟩
      exact (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).comp_contDiffOn (hδa a)
  · intro P _
    have h := sub_eq_meanD hf (P.2 + ψ b) (ψ P.1 - ψ b)
    rw [show P.2 + ψ b + (ψ P.1 - ψ b) = P.2 + ψ P.1 by abel] at h
    rw [h, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    generalize meanD f (P.2 + ψ b, ψ P.1 - ψ b) = L
    generalize ψ P.1 - ψ b = δ
    conv_lhs => rw [eq_sum_single δ]
    simp only [map_add, map_sum, map_smul, Complex.coe_smul]
end GlobalTheory.TorsionForm.Hadamard
