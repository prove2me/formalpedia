-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.adapted_rational_clock_inverse_stops_in_right_continuation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:52:43.786957+00:00
-- url     : https://prove2.me/submissions/f1f820c6-c7c1-464d-abb6-9255de005487

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration Time m)
    (A : Time → Ω → Mass) (hA : ∀ t, Measurable[F t] (A t)) :
    ∃ theta : Mass → Ω → Mass,
      (∀ u, IsStoppingTime F.rightCont (fun w => theta u w)) ∧
      (∀ w, Monotone (fun u => theta u w)) ∧
      (∀ w, Monotone (fun t => A t w) → ∀ u, theta u w = Clock.inverse (fun t => A t w) u) := by
  let r (q : ℚ) : Time := Real.toNNReal q
  let theta (u : Mass) (w : Ω) : Mass :=
    sInf (⋃ q : ℚ, if u < A (r q) w then {(r q : Mass)} else ∅)
  refine ⟨theta,?_,?_,?_⟩
  · intro u t
    have H (s : Time) :
        {w : Ω | theta u w < (s : Mass)} =
          ⋃ q : {q : ℚ // r q < s}, {w | u < A (r q.1) w} := by
      ext w
      simp only [theta,mem_setOf_eq,sInf_lt_iff,mem_iUnion,Subtype.exists]
      constructor
      · rintro ⟨a,⟨q,hq⟩,ha⟩
        by_cases h : u < A (r q) w
        · have e : a = (r q : Mass) := by simpa [h] using hq
          exact ⟨q,ENNReal.coe_lt_coe.mp (e ▸ ha),h⟩
        · simpa [h] using hq
      · rintro ⟨q,hq,h⟩
        exact ⟨(r q : Mass),⟨q,by simp [h]⟩,ENNReal.coe_lt_coe.mpr hq⟩
    change MeasurableSet[F.rightCont t] {w : Ω | theta u w ≤ (t : Mass)}
    rw [Filtration.rightCont_apply, if_pos (inferInstance : (𝓝[>] t).NeBot)]
    refine MeasurableSpace.measurableSet_iInf.mpr fun s => MeasurableSpace.measurableSet_iInf.mpr fun hts => ?_
    have hts' : t < s := hts
    have he : {w : Ω | theta u w ≤ (t : Mass)} =
        ⋂ q : {q : ℚ // t < r q ∧ r q < s}, {w | theta u w < (r q.1 : Mass)} := by
      ext w
      simp only [mem_setOf_eq,mem_iInter,Subtype.forall]
      constructor
      · intro hw q hq
        exact hw.trans_lt (ENNReal.coe_lt_coe.mpr hq.1)
      · intro hw
        by_contra! h
        have hmin : (t : Mass) < min (s : Mass) (theta u w) :=
          lt_min (ENNReal.coe_lt_coe.mpr hts') h
        obtain ⟨v,hv,hv'⟩ := exists_between hmin
        have hvlt : v < (s : Mass) := hv'.trans_le (min_le_left _ _)
        have hev : (v.toNNReal : Mass) = v := ENNReal.coe_toNNReal (ne_top_of_lt hvlt)
        have htv : t < v.toNNReal := ENNReal.coe_lt_coe.mp (hev ▸ hv)
        obtain ⟨q,hq1,hq2⟩ :=
          exists_rat_btwn (NNReal.coe_lt_coe.mpr htv : (t : ℝ) < (v.toNNReal : ℝ))
        have hq0 : 0 ≤ (q : ℝ) := NNReal.zero_le_coe.trans hq1.le
        have hqr : (r q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
        have htq : t < r q := NNReal.coe_lt_coe.mp (hqr ▸ hq1)
        have hqv : (r q : Mass) < v := by
          rw [← hev]
          exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (hqr ▸ hq2))
        exact not_lt_of_ge ((hqv.trans (hv'.trans_le (min_le_right _ _))).le)
          (hw q ⟨htq, ENNReal.coe_lt_coe.mp (hqv.trans hvlt)⟩)
    rw [he]
    apply MeasurableSet.iInter
    intro q
    rw [H]
    apply MeasurableSet.iUnion
    intro z
    have hz : MeasurableSet[F (r z.1)] {w : Ω | u < A (r z.1) w} :=
      hA (r z.1) measurableSet_Ioi
    exact F.mono (lt_trans z.2 q.2.2).le _ hz
  · intro w u v huv
    apply sInf_le_sInf
    apply iUnion_mono
    intro q
    by_cases hq : v < A (r q) w
    · simp [hq,huv.trans_lt hq]
    · simp [hq]
  · intro w hmono u
    apply le_antisymm
    · apply le_sInf
      intro v hv
      have hv' : (v.toNNReal : Mass) = v := ENNReal.coe_toNNReal hv.1
      apply le_of_forall_gt_imp_ge_of_dense
      intro z hz
      by_cases hz' : z = ⊤
      · simp [hz']
      have hzr : (z.toNNReal : Mass) = z := ENNReal.coe_toNNReal hz'
      have hlt : v.toNNReal < z.toNNReal := ENNReal.coe_lt_coe.mp (by simpa only [hv',hzr] using hz)
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt :
        (v.toNNReal : ℝ) < (z.toNNReal : ℝ))
      have hqr : (r q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (NNReal.zero_le_coe.trans hq.le)
      have hAq : u < A (r q) w := hv.2.trans_le (hmono (NNReal.coe_lt_coe.mp (hqr ▸ hq)).le)
      have H : theta u w ≤ (r q : Mass) := sInf_le (mem_iUnion.mpr ⟨q,by simp [hAq]⟩)
      exact H.trans (hzr ▸ ENNReal.coe_le_coe.mpr (NNReal.coe_lt_coe.mp (hqr ▸ hq')).le)
    · apply le_sInf
      intro a ha
      obtain ⟨q,hq⟩ := mem_iUnion.mp ha
      by_cases h : u < A (r q) w
      · have e : a = (r q : Mass) := by simpa [h] using hq
        rw [e]
        have H : (r q : Mass) ∈ {v : Mass | v ≠ ⊤ ∧ u < A v.toNNReal w} :=
          ⟨ENNReal.coe_ne_top, by simpa using h⟩
        exact sInf_le H
      · simpa [h] using hq
