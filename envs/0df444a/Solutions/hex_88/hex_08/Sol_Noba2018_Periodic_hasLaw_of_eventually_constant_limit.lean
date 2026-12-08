-- Prove2me | solution 1 for Noba2018.Periodic.hasLaw_of_eventually_constant_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:03:45.576619+00:00
-- url     : https://prove2.me/submissions/7d97c537-fb67-4633-8065-4990564102bc

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.HasLaw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false



/-- A pointwise eventually constant sequence of measurable random variables
having a common law keeps that law at its eventual value. -/
theorem solution {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure α)
    (K : ℕ → Ω → α) (Y : Ω → α)
    (hKm : ∀ n, Measurable (K n)) (hYm : Measurable Y)
    (hK : ∀ n, HasLaw (K n) ν P)
    (hEq : ∀ ω, ∀ᶠ n in atTop, K n ω = Y ω) :
    HasLaw Y ν P := by
  refine ⟨hYm.aemeasurable,?_⟩
  ext1 A hA
  let a := fun n => (K n ⁻¹' A).indicator (fun _ : Ω => (1 : ℝ≥0∞))
  let b := (Y ⁻¹' A).indicator (fun _ : Ω => (1 : ℝ≥0∞))
  have ha (n : ℕ) : Measurable (a n) := measurable_const.indicator ((hKm n) hA)
  have hD : Tendsto (fun n => ∫⁻ ω, a n ω ∂P) atTop (𝓝 (∫⁻ ω, b ω ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall ha)
      (Eventually.of_forall fun n => Eventually.of_forall fun w => ?_)
      (by simp) (Eventually.of_forall fun w => ?_)
    · by_cases hs : w ∈ K n ⁻¹' A <;> simp [a, hs]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hEq w] with n hn
      have he : w ∈ K n ⁻¹' A ↔ w ∈ Y ⁻¹' A := by
        change K n w ∈ A ↔ Y w ∈ A
        rw [hn]
      change (Y ⁻¹' A).indicator (fun _ : Ω => (1 : ℝ≥0∞)) w =
        (K n ⁻¹' A).indicator (fun _ : Ω => (1 : ℝ≥0∞)) w
      by_cases hw : w ∈ Y ⁻¹' A
      · rw [indicator_of_mem hw, indicator_of_mem (he.2 hw)]
      · rw [indicator_of_notMem hw, indicator_of_notMem (fun hz => hw (he.1 hz))]
  have hIntegral (n : ℕ) : (∫⁻ ω, a n ω ∂P) = ν A := by
    rw [show (∫⁻ ω, a n ω ∂P) = P (K n ⁻¹' A) by
      exact lintegral_indicator_one ((hKm n) hA)]
    exact (hK n).measure_eq (p := fun v => v ∈ A) hA
  have hb : (∫⁻ ω, b ω ∂P) = P (Y ⁻¹' A) := lintegral_indicator_one (hYm hA)
  rw [Measure.map_apply hYm hA]
  simp_rw [hIntegral, hb] at hD
  exact tendsto_nhds_unique hD tendsto_const_nhds


