-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_first_open_entrance_bounded_stop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:57:01.717841+00:00
-- url     : https://prove2.me/submissions/ec798b4e-433d-4dd0-bebc-ae421d1a88c3

import Theorems.hex_bc.hex_f7.Thm_Kyprianou_Ch10_LampertiRepair_adapted_rational_clock_inverse_stops_in_right_continuation
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω S : Type*} [m : MeasurableSpace Ω] [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (F : Filtration Time m) (X : Time → Ω → S)
    (hX : ∀ t, Measurable[F t] (X t))
    (U : Set S) (hU : IsOpen U) (T : Time) :
    ∃ b : Ω → Mass, IsStoppingTime F.rightCont b ∧ (∀ w, b w ≤ (T : Mass)) ∧
      ∀ w, (∀ a, ContinuousWithinAt (fun t => X t w) (Ici a) a) →
        b w = min (sInf {v : Mass | v ≠ ⊤ ∧ X v.toNNReal w ∈ U}) (T : Mass) := by
  classical
  let r (q : ℚ) : Time := Real.toNNReal q
  let V (t : Time) := ⋃ q : {q : ℚ // r q < t}, {w | X (r q.1) w ∈ U}
  let H (t : Time) (w : Ω) : Mass := if w ∈ V t then 1 else 0
  have hV (t : Time) : MeasurableSet[F t] (V t) := by
    apply MeasurableSet.iUnion
    intro q
    exact F.mono q.2.le _ (hX (r q.1) hU.measurableSet)
  have hH (t : Time) : Measurable[F t] (H t) :=
    measurable_const.piecewise (hV t) measurable_const
  have hHm (w : Ω) : Monotone (fun t => H t w) := by
    intro s t hst
    by_cases hs : w ∈ V s
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hs
      have ht : w ∈ V t := mem_iUnion.mpr ⟨⟨q.1,q.2.trans_le hst⟩,hq⟩
      simp [H,hs,ht]
    · simp [H,hs]
  obtain ⟨θ,hθ,_,hInv⟩ := Kyprianou.Ch10.LampertiRepair.adapted_rational_clock_inverse_stops_in_right_continuation F H hH
  let b (w : Ω) := min (θ 0 w) (T : Mass)
  refine ⟨b,?_,fun w => min_le_right _ _,?_⟩
  · intro t
    change MeasurableSet[F.rightCont t] {w | min (θ 0 w) (T : Mass) ≤ (t : Mass)}
    by_cases ht : (T : Mass) ≤ (t : Mass)
    · have hset : {w | min (θ 0 w) (T : Mass) ≤ (t : Mass)} = Set.univ := by
        ext w
        simp [min_le_iff,ht]
      rw [hset]
      exact MeasurableSet.univ
    · have hset : {w | min (θ 0 w) (T : Mass) ≤ (t : Mass)} =
          {w | θ 0 w ≤ (t : Mass)} := by
        ext w
        simp [min_le_iff,ht]
      rw [hset]
      exact hθ 0 t
  intro w hR
  change min (θ 0 w) (T : Mass) = _
  rw [hInv w (hHm w) 0]
  congr 1
  apply le_antisymm
  · apply le_sInf
    intro v hv
    have hvc : (v.toNNReal : Mass) = v := ENNReal.coe_toNNReal hv.1
    apply le_of_forall_gt_imp_ge_of_dense
    intro z hz
    obtain ⟨a,ha,haz⟩ := exists_between hz
    have haTop : a ≠ ⊤ := ne_top_of_lt haz
    have hac : (a.toNNReal : Mass) = a := ENNReal.coe_toNNReal haTop
    have hva : v.toNNReal < a.toNNReal := ENNReal.coe_lt_coe.mp (by simpa only [hvc,hac] using ha)
    have hNear : {t : Time | X t w ∈ U} ∈ 𝓝[≥] v.toNNReal :=
      (hR v.toNNReal).tendsto (hU.mem_nhds hv.2)
    obtain ⟨d,hd,hNear'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hNear
    obtain ⟨q,hq,hqd⟩ := exists_rat_btwn
      (NNReal.coe_lt_coe.mpr (lt_min hd hva) :
        (v.toNNReal : ℝ) < ((min d a.toNNReal : Time) : ℝ))
    have hrq : (r q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (NNReal.zero_le_coe.trans hq.le)
    have hqv : v.toNNReal < r q := NNReal.coe_lt_coe.mp (hrq ▸ hq)
    have hql : r q < min d a.toNNReal := NNReal.coe_lt_coe.mp (hrq ▸ hqd)
    have hUq : X (r q) w ∈ U := hNear' ⟨hqv.le,hql.trans_le (min_le_left _ _)⟩
    have hvA : w ∈ V a.toNNReal :=
      mem_iUnion.mpr ⟨⟨q,hql.trans_le (min_le_right _ _)⟩,hUq⟩
    have hmem : a ∈ {t : Mass | t ≠ ⊤ ∧ 0 < H t.toNNReal w} :=
      ⟨haTop,by simp [H,hvA]⟩
    exact (sInf_le hmem).trans haz.le
  · apply le_sInf
    intro v hv
    have hVw : w ∈ V v.toNNReal := by
      by_contra hn
      simpa [H,hn] using hv.2
    obtain ⟨q,hq⟩ := mem_iUnion.mp hVw
    have hmem : (r q.1 : Mass) ∈ {v : Mass | v ≠ ⊤ ∧ X v.toNNReal w ∈ U} :=
      ⟨ENNReal.coe_ne_top,by
        rw [ENNReal.toNNReal_coe]
        exact (show X (r q.1) w ∈ U from hq)⟩
    exact (sInf_le hmem).trans
      ((ENNReal.coe_le_coe.mpr q.2.le).trans (ENNReal.coe_toNNReal hv.1).le)
