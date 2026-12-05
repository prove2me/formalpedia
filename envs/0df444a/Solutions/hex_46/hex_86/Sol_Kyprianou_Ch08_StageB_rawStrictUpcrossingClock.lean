-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.rawStrictUpcrossingClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:17:44.10842+00:00
-- url     : https://prove2.me/submissions/0b145efb-482c-4282-b26c-8441eac1f7b3

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- On raw path space, the strict upcrossing clock is measurable after
    using just a fixed countable dense set. For right-continuous paths
    it is the exact infimum of all positive strict crossing times. -/
theorem solution :
    ∃ T : ℝ × (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable T ∧
      ∀ (a : ℝ) (f : ℝ≥0 → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        T (a,f) = sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
          0 < t ∧ (t : WithTop ℝ≥0) = u ∧ a < f t} := by
  classical
  obtain ⟨Q,hQc,hQd⟩ := exists_countable_dense ℝ≥0
  letI : Countable Q := hQc.to_subtype
  let R : (ℝ × (ℝ≥0 → ℝ)) → Q → WithTop ℝ≥0 := fun p q =>
    if 0 < (q : ℝ≥0) ∧ p.1 < p.2 (q : ℝ≥0) then (q : ℝ≥0) else ⊤
  let T : ℝ × (ℝ≥0 → ℝ) → WithTop ℝ≥0 := fun p => ⨅ q : Q, R p q
  refine ⟨T, ?_, ?_⟩
  · apply Measurable.iInf
    intro q
    have hE : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => p.2 q) :=
      (show Measurable (fun f : ℝ≥0 → ℝ => f q) from measurable_pi_apply (q : ℝ≥0)).comp
        measurable_snd
    by_cases hq : 0 < (q : ℝ≥0)
    · simpa only [R,hq,true_and] using (Measurable.ite
        (measurableSet_lt measurable_fst hE)
        (measurable_const (a := (q : WithTop ℝ≥0))) (measurable_const (a := (⊤ : WithTop ℝ≥0))))
    · simpa only [R,hq,false_and,if_false] using
        (measurable_const : Measurable (fun _ : ℝ × (ℝ≥0 → ℝ) => (⊤ : WithTop ℝ≥0)))
  · intro a f hf
    let A : Set (WithTop ℝ≥0) := {u | ∃ t : ℝ≥0,
      0 < t ∧ (t : WithTop ℝ≥0) = u ∧ a < f t}
    change T (a,f) = sInf A
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t, ht, rfl, hft⟩
      by_contra! hlt
      have hR : {s : ℝ≥0 | a < f s} ∈ 𝓝[>] t :=
        nhdsWithin_mono _ Ioi_subset_Ici_self (hf t (Ioi_mem_nhds hft))
      obtain ⟨u,hu,hSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hR
      have hNear (v : ℝ≥0) (hv : t < v) (hvT : (v : WithTop ℝ≥0) ≤ T (a,f)) : False := by
        obtain ⟨s,hsQ,hts,hsv⟩ := hQd.exists_between (lt_min hu hv)
        have hs0 : 0 < s := ht.trans hts
        have hfs : a < f s := hSub ⟨hts,hsv.trans_le (min_le_left _ _)⟩
        have hTs : T (a,f) ≤ (s : WithTop ℝ≥0) := by
          have h := iInf_le (R (a,f)) ⟨s,hsQ⟩
          simpa only [T,R,hs0,hfs,true_and,if_true] using h
        exact (not_lt.mpr (hvT.trans hTs))
          (WithTop.coe_lt_coe.mpr (hsv.trans_le (min_le_right _ _)))
      rcases eq_or_ne (T (a,f)) ⊤ with he | he
      · exact hNear u hu (by rw [he]; exact le_top)
      · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp he
        have htv : t < v := WithTop.coe_lt_coe.mp (hlt.trans_eq hv.symm)
        exact hNear v htv hv.le
    · apply le_iInf
      intro q
      by_cases hq : 0 < (q : ℝ≥0) ∧ a < f q
      · simpa only [R,if_pos hq] using
          (sInf_le (show ((q : ℝ≥0) : WithTop ℝ≥0) ∈ A from ⟨q,hq.1,rfl,hq.2⟩))
      · simp only [R,if_neg hq,le_top]
