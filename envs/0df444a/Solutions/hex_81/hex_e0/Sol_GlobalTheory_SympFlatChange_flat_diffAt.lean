-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.flat_diffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:47:12.672888+00:00
-- url     : https://prove2.me/submissions/f55b293e-67d3-4361-a966-a438645ab649

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Theorems.hex_55.hex_db.Thm_GlobalTheory_SympFlatChange_isUnit_im_det
import Theorems.hex_42.hex_76.Thm_GlobalTheory_SympFlatChange_diffAt_inv_entry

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
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) {P : Pt E g}
    (hP : P ∈ cov B g) : DifferentiableAt ℝ (flat τ) P := by
  have hb : P.1 ∈ B := hP.1
  have he : ∀ i j, DifferentiableAt ℝ (fun Q : Pt E g => τ Q.1 i j) P := fun i j =>
    (((hτ.2.1 i j).differentiableAt (hτ.1.mem_nhds hb)).restrictScalars ℝ).comp P
      differentiableAt_fst
  have him : ∀ i j, DifferentiableAt ℝ (fun Q : Pt E g => (τ Q.1).map Complex.im i j) P :=
    fun i j => Complex.imCLM.differentiableAt.comp P (he i j)
  have hre : ∀ i j, DifferentiableAt ℝ (fun Q : Pt E g => (τ Q.1).map Complex.re i j) P :=
    fun i j => Complex.reCLM.differentiableAt.comp P (he i j)
  have hinv := diffAt_inv_entry him (isUnit_im_det (hτ.2.2 _ hb)).ne_zero
  have hzi : ∀ i, DifferentiableAt ℝ (fun Q : Pt E g => (Q.2 i).im) P := fun i =>
    Complex.imCLM.differentiableAt.comp P (by fun_prop : DifferentiableAt ℝ (fun Q : Pt E g => Q.2 i) P)
  have hzr : ∀ i, DifferentiableAt ℝ (fun Q : Pt E g => (Q.2 i).re) P := fun i =>
    Complex.reCLM.differentiableAt.comp P (by fun_prop : DifferentiableAt ℝ (fun Q : Pt E g => Q.2 i) P)
  have hp : ∀ j, DifferentiableAt ℝ (fun Q : Pt E g =>
      ((fun i => (Q.2 i).im) ᵥ* ((τ Q.1).map Complex.im)⁻¹) j) P := by
    intro j
    simp only [vecMul, dotProduct]
    exact DifferentiableAt.fun_sum fun i _ => (hzi i).mul (hinv i j)
  rw [differentiableAt_pi]
  rintro (j | j)
  · exact hp j
  · simp only [flat, flatOf, Sum.elim_inr, Pi.sub_apply]
    refine (hzr j).sub ?_
    simp only [vecMul, dotProduct]
    exact DifferentiableAt.fun_sum fun i _ => (hp i).mul (hre i j)
end GlobalTheory.SympFlatChange
