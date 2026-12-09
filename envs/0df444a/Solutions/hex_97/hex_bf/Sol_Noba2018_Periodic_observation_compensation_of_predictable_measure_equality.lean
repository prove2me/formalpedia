-- Prove2me | solution 1 for Noba2018.Periodic.observation_compensation_of_predictable_measure_equality
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:49:17.423658+00:00
-- url     : https://prove2.me/submissions/c4a70139-1e93-4be4-84f3-d0bf4e15935e

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Turn equality of the observed and intensity measures on the predictable
σ-algebra into the nonnegative compensation identity. The bounded horizon
includes an observation at the right endpoint. -/

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (M : Measure ℝ≥0)
    (hEq : let m := (inferInstance : MeasurableSpace (ℝ≥0 × Ω))
      let obs : Measure (ℝ≥0 × Ω) :=
        Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))
      let vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P
      @Measure.map _ _ m 𝓕.predictable id obs = @Measure.map _ _ m 𝓕.predictable id vol)
    (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable[𝓕.predictable] g) :
    (∫⁻ ω, ∑' n, if T n ω ≤ H then g (T n ω,ω) else 0 ∂P) =
      (Real.toNNReal r : ℝ≥0∞) * ∫⁻ z, g z ∂(M.prod P) := by
  obtain ⟨-, hTmeas, -⟩ := hT
  dsimp only at hEq
  set obs : Measure (ℝ≥0 × Ω) :=
    Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω, ω)) with hobs
  set vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P with hvol
  have hle : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (𝓕.le ⊥ A hA))
      (fun i A hA => measurableSet_Ioi.prod (𝓕.le i A hA))
  have hg_prod : Measurable g := hg.mono hle le_rfl
  have hid : @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) _ 𝓕.predictable id := by
    intro s hs
    simpa using hle s hs
  have key : ∫⁻ z, g z ∂obs = ∫⁻ z, g z ∂vol := by
    have e1 := @lintegral_map _ _ _ 𝓕.predictable obs g id hg hid
    have e2 := @lintegral_map _ _ _ 𝓕.predictable vol g id hg hid
    rw [hEq] at e1
    exact e1.symm.trans e2
  have hpair : ∀ n, Measurable (fun ω => (T n ω, ω)) :=
    fun n => (hTmeas n).prodMk measurable_id
  have hset : ∀ n, MeasurableSet {ω | T n ω ≤ H} :=
    fun n => hTmeas n measurableSet_Iic
  have hfn : ∀ n, Measurable (fun ω => if T n ω ≤ H then g (T n ω, ω) else 0) := by
    intro n
    have h_eq : (fun ω => if T n ω ≤ H then g (T n ω, ω) else 0)
        = {ω | T n ω ≤ H}.indicator (fun ω => g (T n ω, ω)) := by
      funext ω
      by_cases hω : T n ω ≤ H <;> simp [hω]
    rw [h_eq]
    exact (hg_prod.comp (hpair n)).indicator (hset n)
  have term : ∀ n, ∫⁻ ω, (if T n ω ≤ H then g (T n ω, ω) else 0) ∂P
      = ∫⁻ z, g z ∂((P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω, ω))) := by
    intro n
    rw [lintegral_map hg_prod (hpair n), ← lintegral_indicator (hset n)]
    apply lintegral_congr_ae
    filter_upwards with ω
    by_cases hω : T n ω ≤ H <;> simp [hω]
  calc (∫⁻ ω, ∑' n, if T n ω ≤ H then g (T n ω, ω) else 0 ∂P)
      = ∑' n, ∫⁻ ω, (if T n ω ≤ H then g (T n ω, ω) else 0) ∂P :=
        lintegral_tsum (fun n => (hfn n).aemeasurable)
    _ = ∑' n, ∫⁻ z, g z ∂((P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω, ω))) := by
        simp_rw [term]
    _ = ∫⁻ z, g z ∂obs := by
        rw [hobs]
        exact (lintegral_sum_measure g _).symm
    _ = ∫⁻ z, g z ∂vol := key
    _ = (Real.toNNReal r : ℝ≥0∞) * ∫⁻ z, g z ∂(M.prod P) := by
        rw [hvol, lintegral_smul_measure]
        simp [smul_eq_mul]
