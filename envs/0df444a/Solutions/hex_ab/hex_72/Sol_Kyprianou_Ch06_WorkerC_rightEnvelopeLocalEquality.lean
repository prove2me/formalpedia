-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.rightEnvelopeLocalEquality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:57:10.888587+00:00
-- url     : https://prove2.me/submissions/663efbe8-06ac-434e-bb58-8c628206c75d

import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A monotone path that is right-continuous at the current time equals
the infimum of its strictly later dense observations below any horizon. -/
theorem solution (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i, a < d i ∧ d i < b)
    (f : NNReal → NNReal) (t H : NNReal) (ht : t < H)
    (hm : MonotoneOn f (Icc 0 H))
    (hc : ContinuousWithinAt f (Icc t H) t) :
    sInf (f ∘ d '' {i | t < d i ∧ d i < H}) = f t := by
  classical
  let S := f ∘ d '' {i | t < d i ∧ d i < H}
  have hn : S.Nonempty := by
    obtain ⟨i,hi,hj⟩ := hd t H ht
    exact ⟨f (d i),i,⟨hi,hj⟩,rfl⟩
  change sInf S = f t
  apply le_antisymm
  · by_contra! hlt
    have hε : 0 < ((sInf S : NNReal) : Real) - (f t : Real) := by
      exact sub_pos.mpr (by exact_mod_cast hlt)
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousWithinAt_iff.mp hc _ hε
    let b := min H (t + δ.toNNReal)
    have hb : t < b := lt_min ht (lt_add_of_pos_right t (Real.toNNReal_pos.mpr hδ))
    obtain ⟨i,hi,hib⟩ := hd t b hb
    have hH : d i < H := hib.trans_le (min_le_left _ _)
    have hdist : dist (d i) t < δ := by
      have hdi := hib.trans_le (min_le_right H (t + δ.toNNReal))
      have hx : (d i : Real) < (t : Real) + δ := by
        have h := NNReal.coe_lt_coe.mpr hdi
        simpa [Real.coe_toNNReal _ hδ.le] using h
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi.le))]
      linarith
    have hv := hδ' (show d i ∈ Icc t H from ⟨hi.le,hH.le⟩) hdist
    have hle : sInf S ≤ f (d i) := csInf_le' ⟨i,⟨hi,hH⟩,rfl⟩
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (hlt.le.trans hle)))] at hv
    have hh : ((sInf S : NNReal) : Real) ≤ (f (d i) : Real) := by exact_mod_cast hle
    linarith
  · apply le_csInf hn
    rintro _ ⟨i,hi,rfl⟩
    exact hm ⟨zero_le,ht.le⟩ ⟨zero_le,hi.2.le⟩ hi.1.le
