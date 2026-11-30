-- Prove2me | solution 1 for GlobalTheory.FlatFibre.flat_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:30:16.722804+00:00
-- url     : https://prove2.me/submissions/9fe3a39f-a13e-4c58-bde1-1b785210502e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
import Theorems.hex_4d.hex_7c.Thm_GlobalTheory_FlatFibre_inv_entry_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatFibre
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) {P : Pt E g} (hP : P ∈ cov B g) :
    DifferentiableAt ℝ (flat τ) P := by
  have hτe : ∀ i j, DifferentiableAt ℝ (fun Q : Pt E g => τ Q.1 i j) P := fun i j =>
    (((hτ.2.1 i j).differentiableAt (hτ.1.mem_nhds hP.1)).restrictScalars ℝ).comp P
      differentiableAt_fst
  have hre : ∀ i j, DifferentiableAt ℝ (fun Q : Pt E g => (τ Q.1).map Complex.re i j) P :=
    fun i j => Complex.reCLM.differentiableAt.comp P (hτe i j)
  have him : ∀ i j, DifferentiableAt ℝ (fun Q : Pt E g => (τ Q.1).map Complex.im i j) P :=
    fun i j => Complex.imCLM.differentiableAt.comp P (hτe i j)
  have hdet : ((τ P.1).map Complex.im).det ≠ 0 := (hτ.2.2 P.1 hP.1).2.det_pos.ne'
  have hinv := inv_entry_differentiableAt him hdet
  have hzre : ∀ i, DifferentiableAt ℝ (fun Q : Pt E g => (Q.2 i).re) P := fun i =>
    Complex.reCLM.differentiableAt.comp P
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℂ) i).differentiableAt.comp P
        differentiableAt_snd)
  have hzim : ∀ i, DifferentiableAt ℝ (fun Q : Pt E g => (Q.2 i).im) P := fun i =>
    Complex.imCLM.differentiableAt.comp P
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℂ) i).differentiableAt.comp P
        differentiableAt_snd)
  have hp : ∀ i, DifferentiableAt ℝ
      (fun Q : Pt E g => ((fun k => (Q.2 k).im) ᵥ* ((τ Q.1).map Complex.im)⁻¹) i) P := by
    intro i
    simp only [Matrix.vecMul, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ => (hzim k).mul (hinv k i)
  rw [differentiableAt_pi]
  rintro (i | i)
  · exact hp i
  · show DifferentiableAt ℝ (fun Q : Pt E g => (Q.2 i).re -
      (((fun k => (Q.2 k).im) ᵥ* ((τ Q.1).map Complex.im)⁻¹) ᵥ* (τ Q.1).map Complex.re) i) P
    refine (hzre i).sub ?_
    simp only [Matrix.vecMul, dotProduct] at hp ⊢
    exact DifferentiableAt.fun_sum fun k _ => (hp k).mul (hre k i)
end GlobalTheory.FlatFibre
