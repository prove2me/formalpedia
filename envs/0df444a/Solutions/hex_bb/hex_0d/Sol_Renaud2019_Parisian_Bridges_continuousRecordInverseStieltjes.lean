-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.continuousRecordInverseStieltjes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:48.695392+00:00
-- url     : https://prove2.me/submissions/ad5eb63c-d357-4b66-9068-7c0a449054cf

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The Stieltjes measure of a continuous increasing record is Lebesgue
measure in level, mapped back by the strict inverse clock. Levels never
reached are removed before taking the finite time coordinate. -/
theorem solution (f : ℝ≥0 → ℝ) (hf : Monotone f) (hfc : Continuous f) (h0 : f 0 = 0) :
    let A (y : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < f t), (t : ℝ≥0∞)
    let hF : Monotone (fun t : ℝ => f t.toNNReal) := hf.comp (fun _ _ h => Real.toNNReal_mono h)
    let B : Set ℝ := {y | 0 < y ∧ A y < ⊤}
    hF.stieltjesFunction.measure =
      (volume.restrict B).map (fun y => (A y).toReal) := by
  let A (y : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < f t), (t : ℝ≥0∞)
  let F (t : ℝ) := f t.toNNReal
  let hF : Monotone F := hf.comp (fun _ _ h => Real.toNNReal_mono h)
  let B : Set ℝ := {y | 0 < y ∧ A y < ⊤}
  let ν := (volume.restrict B).map (fun y => (A y).toReal)
  have hA : Monotone A := by
    intro y z hyz
    exact le_iInf fun t => le_iInf fun hz => iInf_le_of_le t (iInf_le_of_le (hyz.trans_lt hz) le_rfl)
  have hAM : Measurable A := hA.measurable
  have hF0 (t : ℝ≥0) : 0 ≤ f t := by rw [←h0]; exact hf zero_le
  have hAF (y : ℝ) (t : ℝ≥0) (hy : y < f t) : A y ≤ (t : ℝ≥0∞) :=
    iInf_le_of_le t (iInf_le_of_le hy le_rfl)
  have hAL (y : ℝ) (t : ℝ≥0) (hy : A y ≤ (t : ℝ≥0∞)) : y ≤ f t := by
    by_contra! hNo
    have H : ∀ᶠ u in 𝓝[>] t, f u < y :=
      (hfc.continuousWithinAt : ContinuousWithinAt f (Ioi t) t) (Iio_mem_nhds hNo)
    have he : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
    obtain ⟨u,hfu,htu⟩ := (H.and he).exists
    have hfA : (u : ℝ≥0∞) ≤ A y := by
      refine le_iInf fun v => le_iInf fun hv => ?_
      exact ENNReal.coe_le_coe.mpr (le_of_not_gt fun h => (hfu.not_ge (hv.le.trans (hf h.le))))
    exact (show (t : ℝ≥0∞) < (u : ℝ≥0∞) from ENNReal.coe_lt_coe.mpr htu).not_ge (hfA.trans hy)
  have hν (t : ℝ) : ν (Iic t) = ENNReal.ofReal (F t) := by
    have hMe : MeasurableSet ((fun y => (A y).toReal) ⁻¹' Iic t) :=
      measurableSet_Iic.preimage hAM.ennreal_toReal
    rw [show ν (Iic t) = (volume.restrict B) ((fun y => (A y).toReal) ⁻¹' Iic t) from
        Measure.map_apply hAM.ennreal_toReal measurableSet_Iic,
      Measure.restrict_apply hMe]
    by_cases ht : 0 ≤ t
    · have hL : Ioo (0 : ℝ) (F t) ⊆ ((fun y => (A y).toReal) ⁻¹' Iic t) ∩ B := by
        intro y hy
        have ha := hAF y t.toNNReal hy.2
        have hfin := ha.trans_lt ENNReal.coe_lt_top
        refine ⟨?_,hy.1,hfin⟩
        change (A y).toReal ≤ t
        exact (ENNReal.toReal_le_toReal (ne_of_lt hfin) ENNReal.coe_ne_top).mpr ha |>.trans_eq (by simp [Real.coe_toNNReal _ ht])
      have hR : ((fun y => (A y).toReal) ⁻¹' Iic t) ∩ B ⊆ Ioc (0 : ℝ) (F t) := by
        intro y hy
        have h1 : (A y).toReal ≤ t := hy.1
        have hf : A y ≠ ⊤ := hy.2.2.ne
        have haa : A y ≤ (t.toNNReal : ℝ≥0∞) :=
          (ENNReal.toReal_le_toReal hf ENNReal.coe_ne_top).mp (by simpa [Real.coe_toNNReal _ ht] using h1)
        exact ⟨hy.2.1,hAL y _ haa⟩
      apply le_antisymm
      · exact (measure_mono hR).trans_eq (by rw [Real.volume_Ioc,sub_zero])
      · rw [←sub_zero (F t),←Real.volume_Ioo]
        exact measure_mono hL
    · have hzero : (fun y => (A y).toReal) ⁻¹' Iic t = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro y hy
        exact ht (ENNReal.toReal_nonneg.trans (show (A y).toReal ≤ t from hy))
      rw [hzero,empty_inter,measure_empty]
      simp [F,Real.toNNReal_eq_zero.mpr (le_of_not_ge ht),h0]
  have hF' : Continuous F := hfc.comp continuous_real_toNNReal
  have hFst (t : ℝ) : hF.stieltjesFunction t = F t := by
    rw [hF.stieltjesFunction_eq]
    exact rightLim_eq_of_tendsto ((hF'.continuousAt : ContinuousAt F t).continuousWithinAt)
  change hF.stieltjesFunction.measure = ν
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [StieltjesFunction.measure_Ioc,hFst,hFst,←Iic_sdiff_Iic,
    measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (by rw [hν]; exact ENNReal.ofReal_ne_top),
    hν,hν,ENNReal.ofReal_sub _ (hF0 _)]
