-- Prove2me | solution 1 for Noba2021.Bridges.finiteStrictPassageContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:42:48.87214+00:00
-- url     : https://prove2.me/submissions/849444ec-171a-4490-923b-9275f9467a79

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (a : ℝ) (s : ℝ≥0)
    (hR : ContinuousWithinAt Y (Ici s) s)
    (hS : firstAbove (fun t (_ : Unit) => Y t) a ()=(s:WithTop ℝ≥0)) :
    a≤Y s := by
  by_contra! h
  have H : Y ⁻¹' Iio a ∈ 𝓝[Ici s] s :=
    hR.tendsto (gt_mem_nhds h)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp H
  let δ : ℝ≥0 := s + Real.toNNReal ε
  have hδ : s<δ := lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hε)
  let A : Set (WithTop ℝ≥0) :=
    {v | ∃ t : ℝ≥0, 0<t ∧ a<Y t ∧ v=(t:WithTop ℝ≥0)}
  change sInf A=(s:WithTop ℝ≥0) at hS
  have hsδ : sInf A<(δ:WithTop ℝ≥0) := hS ▸ WithTop.coe_lt_coe.mpr hδ
  obtain ⟨_,⟨t,ht,htY,rfl⟩,htδ⟩ := sInf_lt_iff.mp hsδ
  have hst' : (s:WithTop ℝ≥0)≤(t:WithTop ℝ≥0) :=
    hS ▸ sInf_le (show (t:WithTop ℝ≥0)∈A from ⟨t,ht,htY,rfl⟩)
  have hst := WithTop.coe_le_coe.mp hst'
  have he : (t:ℝ) < (s:ℝ)+ε := by
    have H := NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp htδ)
    simpa [δ,Real.coe_toNNReal _ hε.le] using H
  have hstR : (s:ℝ)≤(t:ℝ) := NNReal.coe_le_coe.mpr hst
  have hD : t∈Metric.ball s ε := by
    rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr hstR)]
    linarith
  exact htY.not_gt (hball ⟨hD,hst⟩)
