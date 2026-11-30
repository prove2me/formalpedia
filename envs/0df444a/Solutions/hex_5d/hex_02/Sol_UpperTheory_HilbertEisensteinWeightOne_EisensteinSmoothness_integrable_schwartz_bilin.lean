-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.integrable_schwartz_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:14:43.042964+00:00
-- url     : https://prove2.me/submissions/a717147a-d549-4077-b1f1-5798c18ac84d

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
import Theorems.hex_a2.hex_21.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_exists_bound_bilD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) {U : Set X} (hU : IsOpen U) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x ∈ U, ∀ v, c * ‖v‖ ≤ ‖B v x‖)
    {κ : α → ℂ} {w : α → V} (hκ : AEStronglyMeasurable κ μ) (hw : AEStronglyMeasurable w μ)
    {k : ℕ} (hint : Integrable (fun a => ‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) μ)
include hc hB hκ hw hint
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution {x : X} (hx : x ∈ U) :
    Integrable (fun a => κ a * Ψ (B (w a) x)) μ := by
  obtain ⟨C, -, hC⟩ := exists_bound_bilD Ψ B hc hB 0 k
  have hm : AEStronglyMeasurable (fun a => κ a * Ψ (B (w a) x)) μ :=
    hκ.mul ((Ψ.continuous.comp (B.continuous.clm_apply continuous_const)).comp_aestronglyMeasurable hw)
  refine (hint.const_mul C).mono' hm (ae_of_all _ fun a => ?_)
  have h := hC x hx (w a)
  rw [bilD, norm_iteratedFDeriv_zero] at h
  rw [norm_mul]
  calc ‖κ a‖ * ‖Ψ (B (w a) x)‖ ≤ ‖κ a‖ * (C * ((1 + ‖w a‖) ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = C * (‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) := by ring
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
