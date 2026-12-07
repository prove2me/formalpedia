-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.stopped_future_factor_from_bounded_slices
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:24:36.478638+00:00
-- url     : https://prove2.me/submissions/5feb6128-c614-417f-a86c-4d5ae9baf889

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal

theorem solution {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure V) [IsProbabilityMeasure Q]
    (θ : Ω → ℝ≥0∞) (hθ : Measurable θ)
    (A : Set Ω) (hA : MeasurableSet A)
    (W : ℕ → Ω → V) (w : Ω → V) (hW : ∀ n, Measurable (W n))
    (hAgree : ∀ (n : ℕ) v, θ v ≤ (n : ℝ≥0∞) → W n v = w v)
    (hJoint : ∀ n : ℕ,
      let B := A ∩ {v | θ v ≤ (n : ℝ≥0∞)}
      P.map (fun v => (B.indicator (fun _ : Ω => (1 : ℝ)) v,W n v)) =
        (P.map (B.indicator (fun _ : Ω => (1 : ℝ)))).prod Q) :
    ∀ C : Set V, MeasurableSet C →
      P ((A ∩ {v | θ v ≠ ⊤}) ∩ w ⁻¹' C) = P (A ∩ {v | θ v ≠ ⊤}) * Q C := by
  intro C hC
  let B (n : ℕ) := A ∩ {v | θ v ≤ (n : ℝ≥0∞)}
  let E (n : ℕ) := B n ∩ w ⁻¹' C
  have hB (n : ℕ) : MeasurableSet (B n) := hA.inter (measurableSet_le hθ measurable_const)
  have hMonoB : Monotone B := by
    intro a b hab v hv
    refine ⟨hv.1,?_⟩
    change θ v ≤ (b : ℝ≥0∞)
    exact (show θ v ≤ (a : ℝ≥0∞) from hv.2).trans (by exact_mod_cast hab)
  have hMonoE : Monotone E := fun _ _ hab => inter_subset_inter_left _ (hMonoB hab)
  have hBN (n : ℕ) : P (E n) = P (B n) * Q C := by
    let i := (B n).indicator (fun _ : Ω => (1 : ℝ))
    have hi : Measurable i := measurable_const.indicator (hB n)
    have hOne : i ⁻¹' ({1} : Set ℝ) = B n := by
      ext v
      by_cases hv : v ∈ B n <;> simp [i,hv]
    have hF : (fun v => (i v,W n v)) ⁻¹' (({1} : Set ℝ) ×ˢ C) = E n := by
      ext v
      change v ∈ i ⁻¹' ({1} : Set ℝ) ∧ W n v ∈ C ↔ v ∈ B n ∧ w v ∈ C
      rw [hOne]
      exact and_congr_right (fun hv => by rw [hAgree n v hv.2])
    have H := congrArg (fun M : Measure (ℝ × V) => M (({1} : Set ℝ) ×ˢ C)) (hJoint n)
    change (P.map fun v => (i v,W n v)) ({1} ×ˢ C) = ((P.map i).prod Q) ({1} ×ˢ C) at H
    rw [Measure.map_apply (hi.prodMk (hW n)) ((measurableSet_singleton _).prod hC), hF,
      Measure.prod_prod, Measure.map_apply hi (measurableSet_singleton _), hOne] at H
    exact H
  have hU : (⋃ n, B n) = A ∩ {v | θ v ≠ ⊤} := by
    ext v
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨hn.1,ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hn.2⟩
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt (θ v).toNNReal
      apply mem_iUnion.mpr
      refine ⟨n,h.1,?_⟩
      change θ v ≤ (n : ℝ≥0∞)
      rw [← ENNReal.coe_toNNReal (show θ v ≠ ⊤ from h.2)]
      exact_mod_cast hn.le
  have hUE : (⋃ n, E n) = (A ∩ {v | θ v ≠ ⊤}) ∩ w ⁻¹' C := by
    rw [← hU, iUnion_inter]
  rw [← hUE,← hU,hMonoE.measure_iUnion,hMonoB.measure_iUnion]
  simp_rw [hBN]
  exact (ENNReal.iSup_mul (fun n => P (B n)) (Q C)).symm
