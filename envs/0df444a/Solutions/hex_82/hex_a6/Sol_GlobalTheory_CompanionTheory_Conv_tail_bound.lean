-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Conv.tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:02.299366+00:00
-- url     : https://prove2.me/submissions/0da12d9e-2ac2-4224-9295-fe00fb7331dd

import Mathlib
import Definitions.hex_5d.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DominatedConvergenceExhaustion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conv
namespace GlobalTheory.CompanionTheory.Conv
theorem _root_.solution {α : Type} [MeasurableSpace α] {μ : Measure α} {S E0 : Set α}
    (hS : MeasurableSet S) (hSE : S ⊆ E0ᶜ) {L ρ Γ : α → ℝ} {a c : ℝ} (ha : 0 ≤ a)
    (hρm : AEStronglyMeasurable ρ μ) (hΓm : AEStronglyMeasurable Γ μ)
    (hρ : ∀ᵐ y ∂μ, 0 ≤ ρ y) (hΓ : ∀ᵐ y ∂μ, y ∉ E0 → |Γ y| ≤ a * L y)
    (hi : IntegrableOn (fun y => L y * ρ y) S μ) (hc : ∫ y in S, L y * ρ y ∂μ ≤ c) :
    IntegrableOn (fun y => Γ y * ρ y) S μ ∧ |∫ y in S, Γ y * ρ y ∂μ| ≤ a * c := by
  have hb : ∀ᵐ y ∂μ.restrict S, ‖Γ y * ρ y‖ ≤ a * (L y * ρ y) := by
    rw [ae_restrict_iff' hS]
    filter_upwards [hρ, hΓ] with y h1 h2 hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h2 (hSE hy)) h1
  have hi' : Integrable (fun y => a * (L y * ρ y)) (μ.restrict S) := Integrable.const_mul hi a
  refine ⟨Integrable.mono' hi' (hΓm.mul hρm).restrict hb, ?_⟩
  calc |∫ y in S, Γ y * ρ y ∂μ| = ‖∫ y in S, Γ y * ρ y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in S, a * (L y * ρ y) ∂μ := norm_integral_le_of_norm_le hi' hb
    _ = a * ∫ y in S, L y * ρ y ∂μ := integral_const_mul _ _
    _ ≤ a * c := mul_le_mul_of_nonneg_left hc ha
end GlobalTheory.CompanionTheory.Conv
