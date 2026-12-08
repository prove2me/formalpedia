-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_bounded_pre_ruin_exposure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:58:56.710877+00:00
-- url     : https://prove2.me/submissions/87ff72f8-cd95-4825-af7a-456e85092269

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ≥0∞) (Z : ℝ≥0 × Ω → ℝ)
    (hZ : ∀ (t : ℝ≥0) (w : Ω), 0 < t → (t : ℝ≥0∞) ≤ τ w → 0 ≤ Z (t,w))
    (hpos : 0 < P {w | 0 < τ w}) :
    let μT := ((volume : Measure ℝ).restrict (Icc 0 1)).map Real.toNNReal
    ∃ n : ℕ, 0 < (μT.prod P) {p : ℝ≥0 × Ω |
      0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ τ p.2 ∧ 0 ≤ Z p ∧ Z p ≤ (n : ℝ)} := by
  let μT := ((volume : Measure ℝ).restrict (Icc 0 1)).map Real.toNNReal
  let r := fun n : ℕ => 1/((n : ℝ≥0)+1)
  have hr0 (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 := by
    dsimp [r]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hU : {w | 0 < τ w} = ⋃ n, {w | (r n : ℝ≥0∞) ≤ τ w} := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro hw
      by_cases h : τ w=⊤
      · exact ⟨0,by rw [h]; exact le_top⟩
      · let z := (τ w).toNNReal
        have hz : (z : ℝ≥0∞)=τ w := ENNReal.coe_toNNReal h
        have hzp : 0 < z := by rw [← ENNReal.coe_pos,hz]; exact hw
        obtain ⟨n,hn⟩ := exists_nat_gt (1/(z:ℝ))
        refine ⟨n,?_⟩
        rw [← hz,ENNReal.coe_le_coe]
        change (1/((n : ℝ≥0)+1)) ≤ z
        apply (div_le_iff₀ (by positivity)).mpr
        have hp : (0 : ℝ) < z := by exact_mod_cast hzp
        have HH := (div_lt_iff₀ hp).mp hn
        exact_mod_cast (show (1 : ℝ) ≤ (z:ℝ)*((n:ℝ)+1) by nlinarith)
    · rintro ⟨n,hn⟩
      exact (ENNReal.coe_pos.mpr (hr0 n)).trans_le hn
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 0 < P {w | (r k : ℝ≥0∞) ≤ τ w} :=
    exists_measure_pos_of_not_measure_iUnion_null (hU ▸ hpos.ne')
  have htpos : 0 < μT (Ioo 0 (r k)) := by
    have H : Ioo (0 : ℝ) (r k : ℝ) ⊆ Real.toNNReal ⁻¹' Ioo 0 (r k) ∩ Icc 0 1 := by
      intro t ht
      refine ⟨⟨Real.toNNReal_pos.mpr ht.1,?_⟩,⟨ht.1.le,ht.2.le.trans (by exact_mod_cast hr1 k)⟩⟩
      have h := (Real.toNNReal_lt_toNNReal_iff (by exact_mod_cast hr0 k)).mpr ht.2
      simpa using h
    change 0 < (((volume : Measure ℝ).restrict (Icc 0 1)).map Real.toNNReal) (Ioo 0 (r k))
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioo,
      Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioo)]
    have Hp : 0 < volume (Ioo (0 : ℝ) (r k : ℝ)) := by
      rw [Real.volume_Ioo,sub_zero]
      exact ENNReal.ofReal_pos.mpr (by exact_mod_cast hr0 k)
    exact Hp.trans_le (measure_mono H)
  let A := fun n : ℕ => {p : ℝ≥0 × Ω |
    0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ τ p.2 ∧ 0 ≤ Z p ∧ Z p ≤ (n : ℝ)}
  have hsub : (Ioo 0 (r k)) ×ˢ {w | (r k : ℝ≥0∞) ≤ τ w} ⊆ ⋃ n, A n := by
    rintro ⟨t,w⟩ hmem
    have ht : t ∈ Ioo 0 (r k) := hmem.1
    have hw : (r k : ℝ≥0∞) ≤ τ w := hmem.2
    have hw' : (t : ℝ≥0∞) ≤ τ w := (ENNReal.coe_le_coe.mpr ht.2.le).trans hw
    obtain ⟨n,hn⟩ := exists_nat_gt (Z (t,w))
    exact mem_iUnion.mpr ⟨n,ht.1,ht.2.le.trans (hr1 k),hw',hZ t w ht.1 hw',hn.le⟩
  have HP : 0 < μT.prod P ((Ioo 0 (r k)) ×ˢ {w | (r k : ℝ≥0∞) ≤ τ w}) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos htpos.ne' hk.ne'
  exact exists_measure_pos_of_not_measure_iUnion_null (HP.trans_le (measure_mono hsub)).ne'
