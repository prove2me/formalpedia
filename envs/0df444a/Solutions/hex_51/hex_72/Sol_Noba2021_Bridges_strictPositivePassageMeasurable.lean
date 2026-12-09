-- Prove2me | solution 1 for Noba2021.Bridges.strictPositivePassageMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:59:04.810359+00:00
-- url     : https://prove2.me/submissions/440ebc00-21c8-47bc-9043-dc8c92ce630f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (U : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (hU : ∀ t, Measurable (U t))
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) :
    @Measurable Ω ℝ≥0∞ _ _ (fun ω => firstAbove U a ω) := by
  let T (ω : Ω) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : 0 < t ∧ a < U t ω), (t : ℝ≥0∞)
  have he (ω : Ω) : (firstAbove U a ω : ℝ≥0∞) = T ω := by
    unfold firstAbove
    apply le_antisymm
    · refine le_iInf (fun t => le_iInf (fun h => ?_))
      exact sInf_le (show (t : WithTop ℝ≥0) ∈ _ from ⟨t,h.1,h.2,rfl⟩)
    · apply le_sInf
      rintro s ⟨t,ht,hu,rfl⟩
      exact (iInf_le _ t).trans (iInf_le _ ⟨ht,hu⟩)
  have hT : Measurable T := by
    refine measurable_of_Iio fun e => ?_
    have hq (ω : Ω) : T ω < e ↔
        ∃ q : ℚ, 0 < Real.toNNReal q ∧ (Real.toNNReal q : ℝ≥0∞) < e ∧
          a < U (Real.toNNReal q) ω := by
      constructor
      · intro h
        obtain ⟨t,ht⟩ := iInf_lt_iff.mp h
        obtain ⟨htn,hte⟩ := iInf_lt_iff.mp ht
        have ha : ∀ᶠ s in 𝓝[Ici t] t, a < U s ω :=
          (hR ω t).eventually (Ioi_mem_nhds htn.2)
        have hb : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ≥0∞) < e :=
          ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds hte)
        have hev : ∀ᶠ s in 𝓝 t, s ∈ Ici t → (s : ℝ≥0∞) < e ∧ a < U s ω := by
          filter_upwards [eventually_nhdsWithin_iff.1 ha,hb] with s h₁ h₂ hs
          exact ⟨h₂,h₁ hs⟩
        obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.1 hev
        obtain ⟨q,hqt,hqε⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
        have hq0 : 0 ≤ (q : ℝ) := t.coe_nonneg.trans hqt.le
        have hqco : ((Real.toNNReal q : ℝ≥0) : ℝ) = (q : ℝ) :=
          Real.coe_toNNReal _ hq0
        have hdist : dist (Real.toNNReal q) t < ε := by
          rw [NNReal.dist_eq,hqco,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
          linarith
        have hqt' : Real.toNNReal q ∈ Ici t := by
          change (t : ℝ) ≤ ((Real.toNNReal q : ℝ≥0) : ℝ)
          simpa [hqco] using hqt.le
        exact ⟨q,htn.1.trans_le hqt',hδ hdist hqt'⟩
      · rintro ⟨q,hqp,hqe,hqu⟩
        exact ((iInf_le _ (Real.toNNReal q)).trans (iInf_le _ ⟨hqp,hqu⟩)).trans_lt hqe
    have hS : T ⁻¹' Iio e =
        ⋃ q : ℚ, ({ω | 0 < Real.toNNReal q} ∩ ({ω | (Real.toNNReal q : ℝ≥0∞) < e} ∩
          {ω | a < U (Real.toNNReal q) ω})) := by
      ext ω
      simpa only [mem_preimage,mem_Iio,mem_iUnion,mem_inter_iff,mem_setOf_eq] using hq ω
    rw [hS]
    exact MeasurableSet.iUnion fun q =>
      (measurableSet_lt measurable_const measurable_const).inter
        ((measurableSet_lt measurable_const measurable_const).inter (measurableSet_lt measurable_const (hU _)))
  let S : Ω → ℝ≥0∞ := fun ω => firstAbove U a ω
  change Measurable S
  have hh : S = T := funext he
  rw [hh]
  exact hT
