-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.inverse_cutoff_measurable_of_measurable_past_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:00:42.897997+00:00
-- url     : https://prove2.me/submissions/ca256e2d-b6a7-40cb-8590-a694ffc28355

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} (F : Time → MeasurableSpace Ω) (A : Ω → Time → Mass)
    (hMono : ∀ w, Monotone (A w))
    (hA : ∀ r s : Time, s ≤ r → @Measurable Ω Mass (F r) inferInstance (fun w => A w s))
    (u : Mass) (r : Time) :
    MeasurableSet[F r] {w | Clock.inverse (A w) u < (r : Mass)} := by
  let J := {q : ℚ // Real.toNNReal (q : ℝ) < r}
  let E := fun q : J => {w | u < A w (Real.toNNReal (q.1 : ℝ))}
  have he : {w | Clock.inverse (A w) u < (r : Mass)} = ⋃ q, E q := by
    ext w
    constructor
    · intro hw
      change sInf {t : Mass | t ≠ ⊤ ∧ u < A w t.toNNReal} < (r : Mass) at hw
      obtain ⟨t,⟨ht,hu⟩,htr⟩ := sInf_lt_iff.mp hw
      have htr' : t.toNNReal < r := by
        rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ht]
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t.toNNReal : ℝ) < (r : ℝ) from htr')
      have hq0 : 0 ≤ (q : ℝ) := t.toNNReal.coe_nonneg.trans hq.le
      have hqlo : t.toNNReal ≤ Real.toNNReal (q : ℝ) := by
        change (t.toNNReal : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
        rw [Real.coe_toNNReal _ hq0]
        exact hq.le
      have hqhi : Real.toNNReal (q : ℝ) < r := by
        change (Real.toNNReal (q : ℝ) : ℝ) < (r : ℝ)
        rwa [Real.coe_toNNReal _ hq0]
      exact mem_iUnion.mpr ⟨⟨q,hqhi⟩,hu.trans_le (hMono w hqlo)⟩
    · intro hw
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw
      change Clock.inverse (A w) u < (r : Mass)
      exact sInf_lt_iff.mpr ⟨(Real.toNNReal (q.1 : ℝ) : Mass),
        ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using (show u < A w (Real.toNNReal (q.1 : ℝ)) from hq)⟩,ENNReal.coe_lt_coe.mpr q.2⟩
  rw [he]
  exact MeasurableSet.iUnion (fun q => (hA r _ q.2.le) measurableSet_Ioi)
