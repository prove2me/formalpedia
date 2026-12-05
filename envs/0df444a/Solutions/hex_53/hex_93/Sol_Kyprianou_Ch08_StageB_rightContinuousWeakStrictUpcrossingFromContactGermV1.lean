-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.rightContinuousWeakStrictUpcrossingFromContactGermV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:22:16.398837+00:00
-- url     : https://prove2.me/submissions/f103bfd8-314b-4bce-a5da-ecb82c20f932

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (a : ℝ)
    (hc : ∀ t, ContinuousWithinAt f (Ici t) t) :
    let X := fun (t : ℝ≥0) (_ : Unit) => f t
    let τw := tauWeakAbove X a ()
    let τs := tauPlus X a ()
    (∀ t : ℝ≥0, τw = (t : WithTop ℝ≥0) → a ≤ f t) ∧
    ((∀ t : ℝ≥0, τw = (t : WithTop ℝ≥0) → a ≤ f t →
        ∀ b : ℝ≥0, t < b → ∃ u : ℝ≥0, t < u ∧ u < b ∧ a < f u) →
      τw = τs) := by
  dsimp only
  let X := fun (t : ℝ≥0) (_ : Unit) => f t
  let τw := tauWeakAbove X a ()
  let τs := tauPlus X a ()
  have hcontact (t : ℝ≥0) (ht : τw = (t : WithTop ℝ≥0)) : a ≤ f t := by
    by_contra hna
    have hn : f t < a := lt_of_not_ge hna
    have hAfter : {u | f u < a} ∈ 𝓝[>] t :=
      ((hc t).mono Ioi_subset_Ici_self).tendsto (Iio_mem_nhds hn)
    obtain ⟨b, htb, hBelow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hAfter
    have hlt : τw < (b : WithTop ℝ≥0) := by
      rw [ht]
      exact WithTop.coe_lt_coe.mpr htb
    unfold τw tauWeakAbove at hlt
    rw [sInf_lt_iff] at hlt
    obtain ⟨_, ⟨u, hu, rfl, hua⟩, hub⟩ := hlt
    have htu : t ≤ u := by
      apply WithTop.coe_le_coe.mp
      rw [← ht]
      exact sInf_le ⟨u, hu, rfl, hua⟩
    rcases eq_or_lt_of_le htu with rfl | htu'
    · exact (not_lt_of_ge hua) hn
    · exact (not_lt_of_ge hua) (hBelow ⟨htu', WithTop.coe_lt_coe.mp hub⟩)
  refine ⟨hcontact, ?_⟩
  intro hg
  have hle : τw ≤ τs := by
    apply le_sInf
    rintro _ ⟨u, hu, rfl, hau⟩
    exact sInf_le ⟨u, hu, rfl, hau.le⟩
  apply le_antisymm hle
  cases hw : τw with
  | top => exact le_top
  | coe t =>
    by_contra h
    obtain ⟨b, htb, hb⟩ := exists_between (lt_of_not_ge h)
    cases b with
    | top => exact (not_lt_of_ge le_top hb).elim
    | coe b =>
      obtain ⟨u, htu, hub, hu⟩ := hg t hw (hcontact t hw) b (WithTop.coe_lt_coe.mp htb)
      have hs : τs ≤ (u : WithTop ℝ≥0) :=
        sInf_le ⟨u, lt_of_le_of_lt zero_le htu, rfl, hu⟩
      exact (not_lt_of_ge hs) ((WithTop.coe_lt_coe.mpr hub).trans hb)
