-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.noFlatOfGapVolterra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:37.431725+00:00
-- url     : https://prove2.me/submissions/06016612-3ec5-423c-8753-fb60499f516f

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false

/-- A nonzero negative jump measure prevents the increasing bounded-variation
scale from becoming constant. Just beyond the first candidate plateau, some
negative jumps land strictly below it, contradicting the Volterra equation. -/
theorem solution (W : ℝ → ℝ) (ν : Measure ℝ) (d : ℝ)
    (hmon : Monotone W) (hC : ContinuousOn W (Ici 0))
    (hneg : ∀ x < 0, W x = 0) (hW0 : 0 < W 0)
    (hCut : ∀ x < 0, ν (Iio x) < ⊤)
    (hNonzero : ∃ ε > 0, 0 < ν (Iio (-ε)))
    (hJ : ∀ b > 0, IntervalIntegrable (fun x => ∫ y in Iio (0 : ℝ), W x-W (x+y) ∂ν) volume 0 b)
    (hV : ∀ x ≥ 0, d*W x = 1+∫ u in (0 : ℝ)..x, ∫ y in Iio (0 : ℝ), W u-W (u+y) ∂ν) :
    ∀ x ≥ 0, ∃ t, x < t ∧ W x < W t := by
  let J (x : ℝ) := ∫ y in Iio (0 : ℝ), W x-W (x+y) ∂ν
  intro x hx
  by_contra! hNo
  let k := W x
  have hk : 0 < k := hW0.trans_le (hmon hx)
  let A := Ici (0 : ℝ) ∩ W ⁻¹' ({k} : Set ℝ)
  have hA : IsClosed A := by
    apply hC.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hAx : x ∈ A := ⟨hx,rfl⟩
  have hAb : BddBelow A := ⟨0,fun _ hy => hy.1⟩
  let c := sInf A
  have hc : c ∈ A := hA.csInf_mem ⟨x,hAx⟩ hAb
  have hc0 : 0 ≤ c := hc.1
  have hcVal : W c = k := hc.2
  have hP (z : ℝ) (hz : c ≤ z) : W z = k := by
    have hl := hmon hz
    rw [hcVal] at hl
    rcases le_total z x with hz' | hz'
    · exact le_antisymm (hmon hz') hl
    · rcases hz'.eq_or_lt with he | hp
      · exact he ▸ rfl
      · exact le_antisymm (hNo z hp) hl
  have hBelow (z : ℝ) (hz : z < c) : W z < k := by
    by_cases hz0 : z < 0
    · rw [hneg z hz0]; exact hk
    · refine lt_of_le_of_ne (by rw [←hcVal]; exact hmon hz.le) ?_
      intro he
      exact hz.not_ge (csInf_le hAb (show z ∈ A from ⟨le_of_not_gt hz0,he⟩))
  obtain ⟨e,he,hνe⟩ := hNonzero
  let b := c+e
  have hcb : c < b := lt_add_of_pos_right _ he
  have hb : 0 < b := hc0.trans_lt hcb
  have hJB : IntervalIntegrable J volume 0 b := hJ b hb
  have hJC : IntervalIntegrable J volume 0 c := by
    rcases hc0.eq_or_lt with he' | hp
    · rw [←he']
    · exact hJ c hp
  have hJI := hJC.symm.trans hJB
  have hEq : (∫ z in c..b, J z) = 0 := by
    have HC := hV c hc0
    have HB := hV b hb.le
    change d*W c = 1+∫ z in (0 : ℝ)..c, J z at HC
    change d*W b = 1+∫ z in (0 : ℝ)..b, J z at HB
    rw [hcVal] at HC
    rw [hP b hcb.le,←integral_add_adjacent_intervals hJC hJI] at HB
    linarith
  have hJ0 (z : ℝ) : 0 ≤ J z := by
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Iio (a:=(0 : ℝ)))] with y hy
    have hy' : y < 0 := hy
    exact sub_nonneg.mpr (hmon (by linarith))
  have hJplus (z : ℝ) (hz : z ∈ Ioo c b) : 0 < J z := by
    let F (y : ℝ) := W z-W (z+y)
    let μ := ν.restrict (Iio (0:ℝ))
    let C := Iio (c-z)
    have hcz : c-z < 0 := sub_neg.mpr hz.1
    have hSub : C ⊆ Iio 0 := Iio_subset_Iio hcz.le
    have hνC : μ C < ⊤ := by
      rw [show μ C = ν C from by
        dsimp [μ,C]
        rw [Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr hSub] ]
      exact hCut _ hcz
    have hMeas : Measurable F := measurable_const.sub
      (hmon.measurable.comp (continuous_const.add continuous_id).measurable)
    have hFI : Integrable F μ := by
      have hd' : Integrable (C.indicator (fun _ => k)) μ :=
        (integrable_indicator_iff measurableSet_Iio).mpr (integrableOn_const hνC.ne)
      refine hd'.mono' hMeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Iio (a:=(0:ℝ)))] with y hy
      have hy' : y < 0 := hy
      have hF0 : 0 ≤ F y := sub_nonneg.mpr (hmon (by linarith))
      rw [Real.norm_eq_abs,abs_of_nonneg hF0]
      by_cases hyC : y ∈ C
      · rw [indicator_of_mem hyC]
        have hWn : 0 ≤ W (z+y) := by
          by_cases h : 0 ≤ z+y
          · exact hW0.le.trans (hmon h)
          · rw [hneg _ (lt_of_not_ge h)]
        exact (sub_le_self _ hWn).trans (hP z hz.1.le).le
      · rw [indicator_of_notMem hyC]
        have hyC' : c-z ≤ y := le_of_not_gt hyC
        dsimp [F]
        rw [hP z hz.1.le,hP (z+y) (by linarith),sub_self]
    have hS : Iio (-e) ⊆ Function.support F := by
      intro y hy
      have hy' : y < -e := hy
      apply ne_of_gt
      change 0 < W z-W (z+y)
      rw [hP z hz.1.le]
      exact sub_pos.mpr (hBelow _ (by have := hz.2; dsimp [b] at this; linarith))
    have hμ : 0 < μ (Function.support F) := by
      refine hνe.trans_le ?_
      calc
        ν (Iio (-e)) = μ (Iio (-e)) := by
          dsimp [μ]
          rw [Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr (Iio_subset_Iio (by linarith))]
        _ ≤ μ (Function.support F) := measure_mono hS
    exact (integral_pos_iff_support_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Iio (a:=(0:ℝ)))] with y hy
      have hy' : y < 0 := hy
      exact sub_nonneg.mpr (hmon (by linarith))) hFI).2 hμ
  have hs : Ioo c b ⊆ Function.support J := fun z hz => (hJplus z hz).ne'
  have hmass : 0 < (volume.restrict (Ioc c b)) (Function.support J) := by
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioc_self,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)
  have hpos : 0 < ∫ z in Ioc c b, J z :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hJ0) hJI.1).2 hmass
  rw [integral_of_le hcb.le] at hEq
  exact hpos.ne' hEq
