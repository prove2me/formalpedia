-- Prove2me | solution 1 for Noba2021.Bridges.positivePoissonIntegralMapTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:27:57.645191+00:00
-- url     : https://prove2.me/submissions/6434d0fa-228e-4199-9c04-c10ecc5ea750

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (N : Measure (ℝ≥0 × ℝ)) (t : ℝ≥0)
    (hN : N (Prod.snd ⁻¹' (Ioi (0:ℝ))ᶜ)=0) :
    let f : ℝ≥0 × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ≥0 => (x:ℝ)) id
    (∫ p in Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ),p.2 ∂(N.map f)) =
      ∫ p in Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ),p.2 ∂N := by
  dsimp only
  let f : ℝ≥0 × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ≥0 => (x:ℝ)) id
  let B : Set (ℝ × ℝ) := Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ)
  let A : Set (ℝ≥0 × ℝ) := Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ)
  have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioi
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hf : Measurable f := measurable_subtype_coe.prodMap measurable_id
  have hS : ∀ᵐ p ∂N, 0<p.2 := by
    rw [ae_iff]
    exact hN
  change (∫ p in B,p.2 ∂(N.map f)) = ∫ p in A,p.2 ∂N
  rw [← integral_indicator hB,← integral_indicator hA,
    integral_map hf.aemeasurable (measurable_snd.indicator hB).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hS] with p hp
  have hEq : f p∈B ↔ p∈A := by
    change ((0:ℝ)<(p.1:ℝ) ∧ (p.1:ℝ)≤t) ∧ 0<p.2 ↔ (0<p.1 ∧ p.1≤t) ∧ True
    simp [hp,NNReal.coe_pos]
  by_cases hh : p∈A
  · rw [indicator_of_mem (hEq.mpr hh),indicator_of_mem hh]
    rfl
  · rw [indicator_of_notMem (hEq.not.mpr hh),indicator_of_notMem hh]
