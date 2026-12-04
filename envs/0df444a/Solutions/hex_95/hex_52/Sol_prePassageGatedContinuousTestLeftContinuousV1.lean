-- Prove2me | solution 1 for prePassageGatedContinuousTestLeftContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:06:41.363092+00:00
-- url     : https://prove2.me/submissions/c9aa2ea5-ab33-491a-b297-1bb13334a6ff

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem strictPrefixSupLeftContinuousV1
    {E : Type} [ConditionallyCompleteLinearOrder E] [TopologicalSpace E] [OrderTopology E]
    (f : NNReal → E) (A : Set NNReal) (h0 : 0 ∈ A) (t : NNReal)
    (ht : 0 < t) (hb : BddAbove {x | ∃ s ∈ A, s < t ∧ f s = x}) :
    Tendsto (fun u : NNReal => sSup {x | ∃ s ∈ A, s < u ∧ f s = x})
      (nhdsWithin t (Iio t)) (nhds (sSup {x | ∃ s ∈ A, s < t ∧ f s = x})) := by
  let D (u : NNReal) : Set E := {x | ∃ s ∈ A, s < u ∧ f s = x}
  have hne : (D t).Nonempty := ⟨f 0,0,h0,ht,rfl⟩
  change Tendsto (fun u => sSup (D u)) (nhdsWithin t (Iio t)) (nhds (sSup (D t)))
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hbD,hab⟩ := exists_lt_of_lt_csSup hne ha
    obtain ⟨s,hs,hst,rfl⟩ := hbD
    have he : ∀ᶠ u in nhdsWithin t (Iio t), s < u :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)
    filter_upwards [he, self_mem_nhdsWithin] with u hsu hut
    have sub : D u ⊆ D t := fun _ ⟨v,hv,hvu,hf⟩ => ⟨v,hv,hvu.trans hut,hf⟩
    exact hab.trans_le (le_csSup (hb.mono sub) ⟨s,hs,hsu,rfl⟩)
  · intro a ha
    have he : ∀ᶠ u in nhdsWithin t (Iio t), 0 < u :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
    filter_upwards [he, self_mem_nhdsWithin] with u hu hut
    have sub : D u ⊆ D t := fun _ ⟨v,hv,hvu,hf⟩ => ⟨v,hv,hvu.trans hut,hf⟩
    have hNu : (D u).Nonempty := ⟨f 0,0,h0,hu,rfl⟩
    exact (csSup_le_csSup hb hNu sub).trans_lt ha

theorem solution
    (f fLeft : NNReal → Real) (A : Set NNReal) (h0 : 0 ∈ A)
    (t : NNReal) (ht : 0 < t)
    (hLeft : Tendsto fLeft (nhdsWithin t (Iio t)) (nhds (fLeft t)))
    (hb : BddAbove {a : Real | ∃ s : NNReal, s < t ∧ f s = a})
    (x z : Real) (test : Real × Real × Real × Real × Real → Real)
    (hTest : Continuous test) :
    let H (u : NNReal) := sSup {a : Real | ∃ s : NNReal, s < u ∧ f s = a}
    let G (u : NNReal) := sSup {s : NNReal | s ∈ A ∧ s < u}
    let W (u : NNReal) := if ∀ s < u, f s ≤ x then
      test ((u : Real) - (G u : Real), (G u : Real), fLeft u + z - x, x - fLeft u, x - H u) else 0
    Tendsto W (nhdsWithin t (Iio t)) (nhds (W t)) := by
  dsimp only
  let H (u : NNReal) := sSup {a : Real | ∃ s : NNReal, s < u ∧ f s = a}
  let G (u : NNReal) := sSup {s : NNReal | s ∈ A ∧ s < u}
  let S (u : NNReal) := ∀ s < u, f s ≤ x
  let Z (u : NNReal) := test ((u : Real) - (G u : Real), (G u : Real), fLeft u + z - x, x - fLeft u, x - H u)
  have hh : Tendsto H (nhdsWithin t (Iio t)) (nhds (H t)) := by
    have b : BddAbove {a : Real | ∃ s ∈ (univ : Set NNReal), s < t ∧ f s = a} := by
      simpa only [mem_univ, true_and] using hb
    simpa only [H, mem_univ, true_and] using
      strictPrefixSupLeftContinuousV1 f univ (mem_univ 0) t ht b
  have hg : Tendsto G (nhdsWithin t (Iio t)) (nhds (G t)) := by
    have eq (u : NNReal) : {s : NNReal | s ∈ A ∧ s < u} =
        {a : NNReal | ∃ s ∈ A, s < u ∧ id s = a} := by
      ext s
      simp only [mem_setOf_eq, id_eq]
      constructor
      · rintro ⟨hs,hu⟩; exact ⟨s,hs,hu,rfl⟩
      · rintro ⟨v,hv,hu,rfl⟩; exact ⟨hv,hu⟩
    have b : BddAbove {a : NNReal | ∃ s ∈ A, s < t ∧ id s = a} := by
      rw [← eq]
      exact ⟨t,fun _ h => h.2.le⟩
    simpa only [G,eq] using strictPrefixSupLeftContinuousV1 id A h0 t ht b
  have htime : Tendsto (fun u : NNReal => u) (nhdsWithin t (Iio t)) (nhds t) :=
    nhdsWithin_le_nhds
  have hz : Tendsto Z (nhdsWithin t (Iio t)) (nhds (Z t)) := by
    exact hTest.continuousAt.tendsto.comp
      ((((NNReal.continuous_coe.tendsto t).comp htime).sub ((NNReal.continuous_coe.tendsto (G t)).comp hg)).prodMk_nhds
        (((NNReal.continuous_coe.tendsto (G t)).comp hg).prodMk_nhds ((hLeft.add_const z |>.sub_const x).prodMk_nhds
          ((tendsto_const_nhds.sub hLeft).prodMk_nhds (tendsto_const_nhds.sub hh)))))
  change Tendsto (fun u => if S u then Z u else 0)
    (nhdsWithin t (Iio t)) (nhds (if S t then Z t else 0))
  by_cases hs : S t
  · rw [if_pos hs]
    refine hz.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hSu : S u := fun s hsu => hs s (hsu.trans hu)
    rw [if_pos hSu]
  · rw [if_neg hs]
    have hx : ∃ s < t, x < f s := by
      simpa [S, not_le, not_forall] using hs
    obtain ⟨s,hst,hxs⟩ := hx
    have he : ∀ᶠ u in nhdsWithin t (Iio t), s < u :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)
    refine (tendsto_const_nhds (x := (0 : Real))).congr' ?_
    filter_upwards [he] with u hu
    rw [if_neg (fun hSu => (not_lt_of_ge (hSu s hu)) hxs)]
