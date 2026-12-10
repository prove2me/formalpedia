-- Prove2me | solution 1 for Mata2024.Bridges.finiteWeightedOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:45:13.633218+00:00
-- url     : https://prove2.me/submissions/3985e068-4c59-4012-bd69-a397ff2ad448

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω T E : Type} [MeasurableSpace Ω] [MeasurableSpace T] [Countable E]
    (P : Measure Ω) (μ : Measure T) (s : Finset E) (p : E → ℝ) (f : E → T → Ω → ℝ)
    (hi : ∀ j ∈ s, p j ≠ 0 → ∀ᵐ ω ∂P, Integrable (fun t => f j t ω) μ)
    (ho : ∀ j ∈ s, p j ≠ 0 → Integrable (fun ω => ∫ t,f j t ω ∂μ) P) :
    (∫ ω, (∫ t, ∑ j ∈ s,p j*f j t ω ∂μ) ∂P) =
      ∑ j ∈ s,p j*(∫ ω,(∫ t,f j t ω ∂μ) ∂P) := by
  classical
  have H (j : E) (hj : j ∈ s) : ∀ᵐ ω ∂P, Integrable (fun t => p j*f j t ω) μ := by
    by_cases h : p j=0
    · simp [h]
    · exact (hi j hj h).mono (fun ω hω => hω.const_mul (p j))
  have hAll : ∀ᵐ ω ∂P, ∀ j ∈ s, Integrable (fun t => p j*f j t ω) μ := (ae_all_iff).mpr (fun j => by
    by_cases hj : j ∈ s
    · exact (H j hj).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ h => (hj h).elim))
  have he : ∀ᵐ ω ∂P, (∫ t, ∑ j ∈ s,p j*f j t ω ∂μ) =
      ∑ j ∈ s,p j*(∫ t,f j t ω ∂μ) := by
    filter_upwards [hAll] with ω ho
    rw [integral_finset_sum s (fun j hj => ho j hj)]
    simp_rw [integral_const_mul]
  have hO (j : E) (hj : j ∈ s) : Integrable (fun ω => p j*(∫ t,f j t ω ∂μ)) P := by
    by_cases h : p j=0
    · simp [h]
    · exact (ho j hj h).const_mul _
  rw [integral_congr_ae he,integral_finset_sum s hO]
  simp_rw [integral_const_mul]
