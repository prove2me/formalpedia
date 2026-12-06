-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.perpetualInfimumAndRegularityObservables
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T22:20:44.628678+00:00
-- url     : https://prove2.me/submissions/1bfc52de-df00-42d4-84df-016adf91af9d

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Countable observations suffice both for the perpetual infimum of a
bounded-below right-continuous path and for immediate negative entrance. -/
theorem solution :
    ∃ J : (ℝ≥0 → ℝ) → ℝ, ∃ S : Set (ℝ≥0 → ℝ), Measurable J ∧ MeasurableSet S ∧
      (∀ f, (∀ t, ContinuousWithinAt f (Ici t) t) → BddBelow (range f) →
        J f = sInf (range f)) ∧
      (∀ f, (∀ t, ContinuousWithinAt f (Ici t) t) →
        (f ∈ S ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ f t < 0)) := by
  let r := fun k : ℚ => (k : ℝ).toNNReal
  let J := fun f : ℝ≥0 → ℝ => ⨅ k : ℚ, f (r k)
  let S := {f : ℝ≥0 → ℝ | ∀ a : ℚ, 0 < a →
    ∃ k : ℚ, 0 < k ∧ k < a ∧ f (r k) < 0}
  have hS : MeasurableSet S := by
    change MeasurableSet {f : ℝ≥0 → ℝ | ∀ a : ℚ, 0 < a →
      ∃ k : ℚ, 0 < k ∧ k < a ∧ f (r k) < 0}
    classical
    have ha (a : ℚ) : MeasurableSet {f : ℝ≥0 → ℝ |
        ∃ k : ℚ, 0 < k ∧ k < a ∧ f (r k) < 0} := by
      rw [setOf_exists]
      exact MeasurableSet.iUnion (fun k => by
        by_cases hk : 0 < k ∧ k < a
        · simpa only [hk.1,hk.2,true_and] using
            measurableSet_lt (measurable_pi_apply (r k)) measurable_const
        · rw [show {f : ℝ≥0 → ℝ | 0 < k ∧ k < a ∧ f (r k) < 0} = ∅ by
            ext f; simp [show ¬ (0 < k ∧ k < a ∧ f (r k) < 0) from fun h => hk ⟨h.1,h.2.1⟩]]
          exact MeasurableSet.empty)
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro a
    by_cases hp : 0 < a
    · simpa only [hp,true_implies] using ha a
    · simp [hp]
  have hr (k : ℚ) (hk : 0 ≤ k) : (r k : ℝ) = (k : ℝ) :=
    Real.coe_toNNReal _ (by exact_mod_cast hk)
  have hNear (f : ℝ≥0 → ℝ) (hf : ∀ t, ContinuousWithinAt f (Ici t) t)
      (t b : ℝ≥0) (htb : t < b) (u : ℝ) (htu : f t < u) :
      ∃ k : ℚ, t < r k ∧ r k < b ∧ f (r k) < u := by
    have hev : ∀ᶠ s in 𝓝[Ici t] t, f s < u := hf t (Iio_mem_nhds htu)
    obtain ⟨v,hv,hV⟩ := (nhdsGE_basis_Ico t).eventually_iff.mp hev
    obtain ⟨k,hk,hkv⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (lt_min hv htb))
    have hk0 : 0 ≤ k := by exact_mod_cast (t.coe_nonneg.trans hk.le)
    have htk : t < r k := NNReal.coe_lt_coe.mp (by simpa only [hr k hk0] using hk)
    have hkv' : r k < min v b := NNReal.coe_lt_coe.mp (by simpa only [hr k hk0] using hkv)
    exact ⟨k,htk,hkv'.trans_le (min_le_right _ _),hV ⟨htk.le,hkv'.trans_le (min_le_left _ _)⟩⟩
  refine ⟨J,S, Measurable.iInf (fun k => measurable_pi_apply (r k)),hS,?_,?_⟩
  · intro f hf hB
    have hB' : BddBelow (range (fun k => f (r k))) := hB.mono (range_comp_subset_range _ _)
    apply le_antisymm _ (le_ciInf fun k => csInf_le hB ⟨r k,rfl⟩)
    apply le_csInf (range_nonempty f)
    rintro _ ⟨t,rfl⟩
    by_contra! h
    obtain ⟨k,_,_,hk⟩ := hNear f hf t (t+1) (lt_add_of_pos_right _ zero_lt_one) (J f) h
    exact hk.not_ge (ciInf_le hB' k)
  · intro f hf
    constructor
    · intro hs ε hε
      obtain ⟨a,ha,haε⟩ := exists_rat_btwn (NNReal.coe_pos.mpr hε)
      have ha' : 0 < a := by exact_mod_cast ha
      obtain ⟨k,hk,hka,hfk⟩ := hs a ha'
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hka' : (k : ℝ) < a := by exact_mod_cast hka
      refine ⟨r k,NNReal.coe_pos.mp (by simpa only [hr k hk.le] using hk'),?_,hfk⟩
      exact NNReal.coe_lt_coe.mp (by simpa only [hr k hk.le] using hka'.trans haε)
    · intro hs a ha
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have har : 0 < r a := NNReal.coe_pos.mp (by simpa only [hr a ha.le] using ha')
      obtain ⟨t, ht, hta, hft⟩ := hs (r a) har
      obtain ⟨k,hk,hka,hfk⟩ := hNear f hf t (r a) hta 0 hft
      have hk₀ : 0 ≤ k := by
        by_contra! hneg
        have : r k = 0 := Real.toNNReal_eq_zero.mpr (by exact_mod_cast hneg.le)
        exact (not_lt_of_ge zero_le) (this ▸ hk)
      refine ⟨k,?_,?_,hfk⟩
      · have hk' := NNReal.coe_pos.mpr (ht.trans hk)
        rw [hr k hk₀] at hk'
        exact_mod_cast hk'
      · have hka' := NNReal.coe_lt_coe.mpr hka
        rw [hr k hk₀,hr a ha.le] at hka'
        exact_mod_cast hka'
