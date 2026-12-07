-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.open_closed_clock_supremum_product_ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:18:19.924348+00:00
-- url     : https://prove2.me/submissions/3dca4571-36ac-43af-a8b6-98ba6eef00cd

import Theorems.hex_06.hex_a2.Thm_Kyprianou_Ch10_Exercise102Repair_open_closed_supremum_of_continuous_running_sup
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (q : ℝ) (hq : 0 < q)
    (g : ℝ≥0 → Ω → ℝ≥0∞)
    (hOpen : Measurable (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iio p.2.toNNReal)))
    (hClosed : Measurable (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iic p.2.toNNReal))) :
    (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iio p.2.toNNReal)) =ᵐ[P.prod (expMeasure q)]
      (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iic p.2.toNNReal)) := by
  let E := expMeasure q
  letI : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure hq
  have hAbs : E ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have hFloor : ∀ᵐ t : ℝ ∂E, 0 < t := by
    rw [ae_iff]
    change E (Ioi 0)ᶜ = 0
    rw [measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ]
    have h1 : E (Ioi 0) = 1 := by
      simpa using AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real q 0 hq le_rfl
    simp [h1]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hOpen hClosed)).mpr
  exact Eventually.of_forall fun w => by
    let S : ℝ≥0 → ℝ≥0∞ := fun r => sSup ((fun s => g s w) '' Iic r)
    have hMon : Monotone S := fun a b hab => sSup_le_sSup (Set.image_mono (Iic_subset_Iic.mpr hab))
    have hCount : ({r : ℝ≥0 | ¬ ContinuousAt S r}).Countable := hMon.countable_not_continuousAt
    have hR : ({t : ℝ | (Real.toNNReal t : ℝ≥0) ∈ {r | ¬ ContinuousAt S r}} ∩ Ioi 0).Countable := by
      have hSub : {t : ℝ | (Real.toNNReal t : ℝ≥0) ∈ {r | ¬ ContinuousAt S r}} ∩ Ioi 0 ⊆
          (fun r : ℝ≥0 => (r : ℝ)) '' {r : ℝ≥0 | ¬ ContinuousAt S r} := by
        intro t ht
        exact ⟨Real.toNNReal t,ht.1,Real.coe_toNNReal _ ht.2.le⟩
      exact (hCount.image _).mono hSub
    have hGood := hAbs.ae_le (hR.ae_notMem (volume : Measure ℝ))
    filter_upwards [hFloor,hGood] with t ht ht'
    have hC : ContinuousAt S t.toNNReal := by
      by_contra hn
      exact ht' ⟨hn,ht⟩
    exact Kyprianou.Ch10.Exercise102Repair.open_closed_supremum_of_continuous_running_sup _ _ (Real.toNNReal_pos.mpr ht) hC
