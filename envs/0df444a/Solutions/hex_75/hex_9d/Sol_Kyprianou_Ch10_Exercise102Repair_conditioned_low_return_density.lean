-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.conditioned_low_return_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:45:47.969951+00:00
-- url     : https://prove2.me/submissions/471c0379-1beb-46e5-b537-3b79d1cd6743

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv
import Theorems.hex_83.hex_33.Thm_Kyprianou_Ch10_Grey_first_observation_two_measure_bound

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem solution
    {Ω ι : Type*} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (P Q : Measure Ω) (past : ι → MeasurableSpace Ω) (hp : Monotone past)
    (hm : ∀ i, past i ≤ m) (D : ι → Ω → ℝ≥0∞)
    (hD : ∀ i, Measurable[past i] (D i))
    (hr : ∀ i (B : Set Ω), MeasurableSet[past i] B →
      Q B = ∫⁻ w in B, D i w ∂P)
    (hQ : Q univ ≤ 1) (lo hi : ℝ≥0∞) (h0 : hi ≠ 0) (ht : hi ≠ ⊤) :
    Q {w | ∃ i j : ι, i ≤ j ∧ hi ≤ D i w ∧ D j w ≤ lo} ≤ lo * hi⁻¹ := by
  let H : ι → Set Ω := fun i => {w | hi ≤ D i w}
  let A : ι → Set Ω := fun j => {w | D j w ≤ lo ∧ ∃ i : ι, i ≤ j ∧ w ∈ H i}
  have hH (i : ι) : MeasurableSet[past i] (H i) := by
    letI : MeasurableSpace Ω := past i
    exact measurableSet_le measurable_const (hD i)
  have hA (j : ι) : MeasurableSet[past j] (A j) := by
    letI : MeasurableSpace Ω := past j
    have hU : MeasurableSet[past j] (⋃ i : {i : ι // i ≤ j}, H i) :=
      MeasurableSet.iUnion (fun i => hp i.2 _ (hH i))
    have hE : A j = {w | D j w ≤ lo} ∩ (⋃ i : {i : ι // i ≤ j}, H i) := by
      ext w
      simp only [A,mem_ofPred_eq,mem_inter_iff,mem_iUnion,Subtype.exists]
      constructor <;> rintro ⟨hl,i,hi,hw⟩ <;> exact ⟨hl,i,hi,hw⟩
    exact hE ▸ (measurableSet_le (hD j) measurable_const).inter hU
  have hHigh (i : ι) (B : Set Ω) (hB : MeasurableSet[past i] B) (hSub : B ⊆ H i) :
      P B ≤ hi⁻¹ * Q B := by
    have hL : hi * P B ≤ Q B := by
      rw [hr i B hB, ← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hm i B hB)] with w hw
      exact hSub hw
    calc
      P B = hi⁻¹ * (hi * P B) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
      _ ≤ hi⁻¹ * Q B := mul_le_mul' le_rfl hL
  have highBound : P (⋃ i, H i) ≤ hi⁻¹ := by
    calc
      _ ≤ hi⁻¹ * Q (⋃ i, H i) :=
        Kyprianou.Ch10.Grey.first_observation_two_measure_bound Q P past hp hm H hH hi⁻¹ hHigh
      _ ≤ hi⁻¹ * 1 := mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans hQ)
      _ = _ := mul_one _
  have hLow (j : ι) (B : Set Ω) (hB : MeasurableSet[past j] B) (hSub : B ⊆ A j) :
      Q B ≤ lo * P B := by
    rw [hr j B hB, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hm j B hB)] with w hw
    exact (hSub hw).1
  have hUnion : {w | ∃ i j : ι, i ≤ j ∧ hi ≤ D i w ∧ D j w ≤ lo} = ⋃ j, A j := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,A,H]
    constructor
    · rintro ⟨i,j,hij,hh,hl⟩
      exact ⟨j,hl,i,hij,hh⟩
    · rintro ⟨j,hl,i,hij,hh⟩
      exact ⟨i,j,hij,hh,hl⟩
  rw [hUnion]
  apply (Kyprianou.Ch10.Grey.first_observation_two_measure_bound P Q past hp hm A hA lo hLow).trans
  apply mul_le_mul' le_rfl
  apply LE.le.trans (measure_mono ?_) highBound
  intro w hw
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  obtain ⟨i,_,hiw⟩ := hj.2
  exact mem_iUnion.mpr ⟨i,hiw⟩
