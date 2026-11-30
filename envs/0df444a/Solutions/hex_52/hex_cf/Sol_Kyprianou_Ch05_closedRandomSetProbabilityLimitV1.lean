-- Prove2me | solution 1 for Kyprianou.Ch05.closedRandomSetProbabilityLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:44:30.154627+00:00
-- url     : https://prove2.me/submissions/50aef919-6ad0-4506-b4aa-f25506514858

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Ω → Set ℝ) (hc : ∀ ω, IsClosed (C ω))
    (hm : ∀ x : ℝ, MeasurableSet {ω | x ∈ C ω})
    (x : ℕ → ℝ) (z : ℝ) (hx : Tendsto x atTop (nhds z))
    (a : ℝ≥0∞) (ha : ∀ n, a ≤ P {ω | x n ∈ C ω}) :
    a ≤ P {ω | z ∈ C ω} := by
  let B (n : ℕ) : Set Ω := ⋃ k : ℕ, ⋃ (_ : n ≤ k), {ω | x k ∈ C ω}
  have hB : Antitone B := by
    intro n m hnm ω hω
    obtain ⟨k, hk⟩ := mem_iUnion.mp hω
    obtain ⟨h, hw⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hnm.trans h, hw⟩⟩
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm (x k)
  have hBa (n : ℕ) : a ≤ P (B n) :=
    (ha n).trans (measure_mono fun ω hw =>
      mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hw⟩⟩)
  have hsub : (⋂ n, B n) ⊆ {ω | z ∈ C ω} := by
    intro ω hω
    apply (hc ω).mem_of_frequently_of_tendsto _ hx
    rw [frequently_atTop]
    intro n
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hω n)
    obtain ⟨hnk, hw⟩ := mem_iUnion.mp hk
    exact ⟨k, hnk, hw⟩
  calc
    a ≤ ⨅ n, P (B n) := le_iInf hBa
    _ = P (⋂ n, B n) := (hB.measure_iInter
      (fun n => (hBm n).nullMeasurableSet) ⟨0, measure_ne_top P _⟩).symm
    _ ≤ P {ω | z ∈ C ω} := measure_mono hsub

