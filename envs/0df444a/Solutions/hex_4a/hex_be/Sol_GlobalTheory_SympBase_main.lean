-- Prove2me | solution 1 for GlobalTheory.SympBase.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:16.471497+00:00
-- url     : https://prove2.me/submissions/5d6aa7b3-790f-430c-b537-7738ea273613

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Theorems.hex_2a.hex_1b.Thm_GlobalTheory_SympBase_isUnit_den
import Theorems.hex_c7.hex_d4.Thm_GlobalTheory_SympBase_moeb_isSiegel
import Theorems.hex_b9.hex_c9.Thm_GlobalTheory_SympBase_differentiableOn_inv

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
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
namespace GlobalTheory.SympBase
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ →
    ∀ γ : Sp g, IsPeriodMap B (fun b => moeb γ (τ b)) ∧ (∀ b ∈ B, IsUnit (den γ (τ b))) ∧
      DifferentiableOn ℂ (reframe τ γ) (cov B g) := by
  intro g E _ _ _ B τ hτ γ
  have hu : ∀ b ∈ B, IsUnit (den γ (τ b)) := fun b hb => isUnit_den γ (hτ.2.2 b hb)
  have hden : ∀ i j, DifferentiableOn ℂ (fun b => den γ (τ b) i j) B := by
    intro i j
    simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    exact (DifferentiableOn.fun_sum fun k _ => (hτ.2.1 k j).const_mul _).add
      (differentiableOn_const _)
  have hinv : ∀ i j, DifferentiableOn ℂ (fun b => (den γ (τ b))⁻¹ i j) B :=
    differentiableOn_inv (fun b => den γ (τ b)) hden
      (fun b hb => ((isUnit_iff_isUnit_det _).1 (hu b hb)).ne_zero)
  refine ⟨⟨hτ.1, fun i j => ?_, fun b hb => moeb_isSiegel γ (hτ.2.2 b hb)⟩, hu, ?_⟩
  · simp only [moeb, Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply]
    refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul ?_ (hinv k j)
    exact (DifferentiableOn.fun_sum fun l _ => (hτ.2.1 l k).const_mul _).add
      (differentiableOn_const _)
  · have hfst : Set.MapsTo Prod.fst (cov B g) B := fun P hP => hP.1
    refine DifferentiableOn.prodMk differentiableOn_fst ?_
    rw [differentiableOn_pi]
    intro j
    simp only [Matrix.vecMul, dotProduct]
    refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul ?_ ?_
    · exact (by fun_prop : Differentiable ℂ (fun P : Pt E g => P.2 k)).differentiableOn
    · exact (hinv k j).comp differentiableOn_fst hfst
end GlobalTheory.SympBase
