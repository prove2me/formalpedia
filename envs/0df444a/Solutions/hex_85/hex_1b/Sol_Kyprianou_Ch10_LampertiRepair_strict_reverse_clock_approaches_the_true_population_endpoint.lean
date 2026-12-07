-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_reverse_clock_approaches_the_true_population_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:51:38.102973+00:00
-- url     : https://prove2.me/submissions/f6ecf552-bca8-45b6-89aa-23f8aff12027

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : Time → Mass) (hA : Monotone A) (L e : Mass)
    (hStrict : ∀ t : Time, (t : Mass) < e → A t < L)
    (hReach : ∀ u < L, ∃ t : Time, (t : Mass) < e ∧ u < A t) :
    (e = ⊤ → Tendsto (fun u => (Clock.inverse A u).toNNReal) (𝓝[<] L) atTop) ∧
    (e ≠ ⊤ → Tendsto (fun u => (Clock.inverse A u).toNNReal)
      (𝓝[<] L) (𝓝[<] e.toNNReal)) := by
  have invStrict (u : Mass) (hu : u < L) :
      Clock.inverse A u < e := by
    obtain ⟨t,ht,huA⟩ := hReach u hu
    have H : Clock.inverse A u ≤ (t : Mass) := by
      exact sInf_le (a := (t : Mass)) (by
        change (t : Mass) ≠ ⊤ ∧ u < A (t : Mass).toNNReal
        exact ⟨ENNReal.coe_ne_top,by simpa using huA⟩)
    exact H.trans_lt ht
  have lower (u : Mass) (t : Time) (ht : A t < u) : (t : Mass) ≤ Clock.inverse A u := by
    apply le_sInf
    intro v hv
    by_contra! hvt
    have hv' : v.toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hv.1]
      exact hvt.le
    exact (not_lt_of_ge ((hA hv').trans ht.le)) hv.2
  have ltL : ∀ᶠ u in 𝓝[<] L, u < L := self_mem_nhdsWithin
  have past (t : Time) (ht : (t : Mass) < e) :
      ∀ᶠ u in 𝓝[<] L, t ≤ (Clock.inverse A u).toNNReal := by
    have H : ∀ᶠ u in 𝓝[<] L, A t < u :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds (hStrict t ht))
    filter_upwards [ltL,H] with u hu hx
    have hn := ne_top_of_lt (invStrict u hu)
    rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hn]
    exact lower u t hx
  constructor
  · intro he
    apply tendsto_atTop.mpr
    intro t
    exact past t (he.symm ▸ ENNReal.coe_lt_top)
  · intro he
    have hlt : ∀ᶠ u in 𝓝[<] L, (Clock.inverse A u).toNNReal < e.toNNReal := by
      filter_upwards [ltL] with u hu
      have hh := invStrict u hu
      rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal (ne_top_of_lt hh),ENNReal.coe_toNNReal he]
      exact hh
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,hlt⟩
    · intro t ht
      obtain ⟨s,hts,hse⟩ := exists_between ht
      have hs : (s : Mass) < e := by
        rw [← ENNReal.coe_toNNReal he,ENNReal.coe_lt_coe]
        exact hse
      exact (past s hs).mono fun u hu => hts.trans_le hu
    · intro t ht
      exact hlt.mono fun u hu => hu.trans ht
