-- Prove2me | solution 1 for GlobalTheory.TorsionForm.ReframeHor.fderiv_reframe_hor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:57:20.758797+00:00
-- url     : https://prove2.me/submissions/d7c21f56-b357-42b4-86e1-bb8ddd8e28db

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_cb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontal
import Theorems.hex_a0.hex_59.Thm_GlobalTheory_TorsionForm_ReframeHor_flatOf_per_eq
import Theorems.hex_8d.hex_89.Thm_GlobalTheory_TorsionForm_ReframeHor_per_flatOf_eq
import Theorems.hex_17.hex_6e.Thm_GlobalTheory_TorsionForm_ReframeHor_isUnit_det_im
import Theorems.hex_c9.hex_78.Thm_GlobalTheory_TorsionForm_ReframeHor_fderiv_flatCurve
import Theorems.hex_48.hex_12.Thm_GlobalTheory_TorsionForm_ReframeHor_differentiableAt_flatCurve
import Theorems.hex_4a.hex_be.Thm_GlobalTheory_SympBase_main
import Theorems.hex_a8.hex_12.Thm_GlobalTheory_TorsionForm_per_vecMul_den_inv_eq_per_moeb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.ReframeHor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.ReframeHor
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g),
    IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ∀ P ∈ cov B g, ∀ v : E,
      fderiv ℝ (reframe τ γ) P (hor τ P v) =
        hor (fun b => moeb γ (τ b)) (reframe τ γ P) v := by
  intro E _ _ _ g B τ γ hτ hτ' P hP v
  obtain ⟨-, hu, hRon⟩ := GlobalTheory.SympBase.main hτ γ
  have hB : IsOpen B := hτ.1
  have hb₀ : P.1 ∈ B := hP.1
  have hcov : IsOpen (cov B g) := hB.prod isOpen_univ
  have hRd : DifferentiableAt ℝ (reframe τ γ) P :=
    ((hRon P hP).differentiableAt (hcov.mem_nhds hP)).restrictScalars ℝ
  have hσ : ∀ i j, DifferentiableAt ℂ (fun b => τ b i j) P.1 := fun i j =>
    (hτ.2.1 i j).differentiableAt (hB.mem_nhds hb₀)
  have hσ' : ∀ i j, DifferentiableAt ℂ (fun b => moeb γ (τ b) i j) P.1 := fun i j =>
    (hτ'.2.1 i j).differentiableAt (hB.mem_nhds hb₀)
  set x : Fl g := flat τ P with hx
  set y : Fl g := x ᵥ* (γ⁻¹).mat with hy
  have hP2 : per (τ P.1) x = P.2 := per_flatOf_eq (isUnit_det_im (hτ.2.2 _ hb₀)) P.2
  have hc0 : ((P.1, per (τ P.1) x) : Pt E g) = P := Prod.ext rfl hP2
  have heq : (reframe τ γ ∘ fun b => ((b, per (τ b) x) : Pt E g)) =ᶠ[𝓝 P.1]
      fun b => ((b, per (moeb γ (τ b)) y) : Pt E g) := by
    filter_upwards [hB.mem_nhds hb₀] with b hb
    simp only [Function.comp, reframe]
    rw [per_vecMul_den_inv_eq_per_moeb γ (τ b) x (hu b hb)]
  have hflat : flat (fun b => moeb γ (τ b)) (reframe τ γ P) = y := by
    simp only [flat, reframe]
    rw [← hP2, per_vecMul_den_inv_eq_per_moeb γ (τ P.1) x (hu _ hb₀)]
    exact flatOf_per_eq (isUnit_det_im (hτ'.2.2 _ hb₀)) y
  have hRd' : DifferentiableAt ℝ (reframe τ γ) ((P.1, per (τ P.1) x) : Pt E g) := by
    rw [hc0]; exact hRd
  have hcomp := fderiv_comp (𝕜 := ℝ) P.1 hRd' (differentiableAt_flatCurve τ hσ x)
  have h1 : hor τ P v = fderiv ℝ (fun b => ((b, per (τ b) x) : Pt E g)) P.1 v := by
    rw [fderiv_flatCurve τ hσ x v]; rfl
  calc fderiv ℝ (reframe τ γ) P (hor τ P v)
      = fderiv ℝ (reframe τ γ ∘ fun b => ((b, per (τ b) x) : Pt E g)) P.1 v := by
        rw [hcomp, h1, hc0]; rfl
    _ = fderiv ℝ (fun b => ((b, per (moeb γ (τ b)) y) : Pt E g)) P.1 v := by
        rw [heq.fderiv_eq]
    _ = hor (fun b => moeb γ (τ b)) (reframe τ γ P) v := by
        rw [fderiv_flatCurve _ hσ' y v]
        simp only [hor, hflat]
        rfl
end GlobalTheory.TorsionForm.ReframeHor
