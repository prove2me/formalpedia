-- Prove2me | solution 1 for commonLawsTransferThroughEventuallyExactMeshesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:33:06.668199+00:00
-- url     : https://prove2.me/submissions/8f51e440-b459-492e-aac0-23a924356479

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' V : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace V]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → V) (Y : Ω' → V) (hX : Measurable X) (hY : Measurable Y)
    (Xn : Nat → Ω → V) (Yn : Nat → Ω' → V) (hXn : ∀ n, Measurable (Xn n))
    (hYn : ∀ n, Measurable (Yn n))
    (hXlim : ∀ᵐ w ∂P, ∀ᶠ n in atTop, Xn n w = X w)
    (hYlim : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, Yn n w = Y w)
    (hLaw : ∀ n, Measure.map (Xn n) P = Measure.map (Yn n) Q) :
    Measure.map X P = Measure.map Y Q := by
  classical
  have helper {W : Type} [MeasurableSpace W] (μ : Measure W) [IsFiniteMeasure μ]
      (f : W → V) (hf : Measurable f) (fn : Nat → W → V) (hfn : ∀ n, Measurable (fn n))
      (hLim : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, fn n w = f w)
      (S : Set V) (hS : MeasurableSet S) :
      Tendsto (fun n => (Measure.map (fn n) μ) S) atTop (nhds ((Measure.map f μ) S)) := by
    let D (n : Nat) := fn n ⁻¹' S
    let G := f ⁻¹' S
    let bf (n : Nat) : W → ENNReal := (D n).indicator (fun _ => 1)
    let b : W → ENNReal := G.indicator (fun _ => 1)
    have hG : MeasurableSet G := hf hS
    have hD (n : Nat) : MeasurableSet (D n) := hfn n hS
    have hbLim : ∀ᵐ w ∂μ, Tendsto (fun n => bf n w) atTop (nhds (b w)) := by
      filter_upwards [hLim] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw] with n hn
      have he : w ∈ D n ↔ w ∈ G := by change fn n w ∈ S ↔ f w ∈ S; rw [hn]
      by_cases hh : w ∈ G
      · simp only [b,bf,Set.indicator_of_mem hh,Set.indicator_of_mem (he.mpr hh)]
      · simp only [b,bf,Set.indicator_of_notMem hh,Set.indicator_of_notMem (fun h => hh (he.mp h))]
    have ht := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := bf) (f := b) (fun _ => 1)
      (fun n => measurable_const.indicator (hD n))
      (fun n => Eventually.of_forall (fun w => by
        change (D n).indicator (fun _ => (1 : ENNReal)) w ≤ 1
        by_cases h : w ∈ D n <;> simp [h]))
      (by rw [lintegral_const,one_mul]; exact measure_ne_top _ _) hbLim
    have hFin (n : Nat) : (∫⁻ w, bf n w ∂μ) = (Measure.map (fn n) μ) S := by
      rw [Measure.map_apply (hfn n) hS,show bf n = (D n).indicator (fun _ => 1) from rfl,
        lintegral_indicator_const (hD n),one_mul]
    have hOut : (∫⁻ w, b w ∂μ) = (Measure.map f μ) S := by
      rw [Measure.map_apply hf hS,show b = G.indicator (fun _ => 1) from rfl,
        lintegral_indicator_const hG,one_mul]
    simpa only [hFin,hOut] using ht
  ext S hS
  have hP := helper P X hX Xn hXn hXlim S hS
  have hQ := helper Q Y hY Yn hYn hYlim S hS
  have he : (fun n => (Measure.map (Xn n) P) S) = (fun n => (Measure.map (Yn n) Q) S) := by
    funext n
    rw [hLaw n]
  rw [he] at hP
  exact tendsto_nhds_unique hP hQ
