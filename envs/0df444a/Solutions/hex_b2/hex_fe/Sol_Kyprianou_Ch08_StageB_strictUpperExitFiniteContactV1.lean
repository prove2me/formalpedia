-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictUpperExitFiniteContactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:40:43.401102+00:00
-- url     : https://prove2.me/submissions/6175ae37-4c82-451e-83e5-3b0282ca4fd6

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (a : ℝ) (h0 : f 0 ≤ a)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hj : ∀ t > 0, ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l) ∧ f t ≤ l) :
    let τ := tauPlus (fun t (_ : Unit) => f t) a ()
    (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → f t ≤ a) ∧
    (∀ t : ℝ≥0, τ = (t : WithTop ℝ≥0) → f t = a) := by
  intro τ
  have hBefore (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < τ) : f t ≤ a := by
    rcases (zero_le : 0 ≤ t).eq_or_lt with he | hp
    · simpa only [← he] using h0
    · by_contra hf
      exact (not_lt_of_ge (sInf_le ⟨t, hp, rfl, lt_of_not_ge hf⟩ : τ ≤ (t : WithTop ℝ≥0))) ht
  refine ⟨hBefore, ?_⟩
  intro t ht
  apply le_antisymm
  · rcases (zero_le : 0 ≤ t).eq_or_lt with he | hp
    · simpa only [← he] using h0
    · obtain ⟨l, hLim, hl⟩ := hj t hp
      haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
      have hb : ∀ᶠ r in 𝓝[<] t, f r ≤ a := by
        filter_upwards [self_mem_nhdsWithin] with r hr'
        exact hBefore r (ht ▸ WithTop.coe_lt_coe.mpr hr')
      exact hl.trans (le_of_tendsto hLim hb)
  · by_contra hn
    have hBelow : {u | f u < a} ∈ 𝓝[>] t :=
      ((hr t).mono Ioi_subset_Ici_self).tendsto (Iio_mem_nhds (lt_of_not_ge hn))
    obtain ⟨b, htb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hBelow
    have hlt : τ < (b : WithTop ℝ≥0) := ht.symm ▸ WithTop.coe_lt_coe.mpr htb
    unfold τ tauPlus at hlt
    rw [sInf_lt_iff] at hlt
    obtain ⟨_, ⟨u, hu, rfl, hua⟩, hub⟩ := hlt
    have htu : t ≤ u := by
      apply WithTop.coe_le_coe.mp
      rw [← ht]
      exact sInf_le ⟨u, hu, rfl, hua⟩
    rcases htu.eq_or_lt with he | hp
    · exact (not_lt_of_ge ((lt_of_not_ge hn).le)) (he ▸ hua)
    · exact (not_lt_of_ge hua.le) (hs ⟨hp, WithTop.coe_lt_coe.mp hub⟩)
