-- Prove2me | solution 1 for GlobalTheory.Bergman.finite_and_finrank_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:52:23.939801+00:00
-- url     : https://prove2.me/submissions/6e4a0f37-5f8e-43bb-b144-4afdc78938a2

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_Bergman_finite_and_finrank_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.Bergman
theorem _root_.solution (p : X → V → ℝ)
    (hp : ∀ x, ∃ l : V →ₗ[ℂ] ℂ, ∀ f, p x f = ‖l f‖)
    (hmeas : ∀ f, AEStronglyMeasurable (fun x => p x f) μ)
    (hsep : ∀ f, (∀ x, p x f = 0) → f = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f x, p x f ^ 2 ≤ C * ∫ y, p y f ^ 2 ∂μ) :
    FiniteDimensional ℂ V ∧ (finrank ℂ V : ℝ) ≤ C := by
  choose l hl using hp
  simp_rw [hl] at hmeas hsep h
  exact finite_and_finrank_le (E := fun _ => ℂ) (fun _ => by simp) l hmeas
    (fun f hf => hsep f fun x => by simp [hf x]) hC h
end GlobalTheory.Bergman
