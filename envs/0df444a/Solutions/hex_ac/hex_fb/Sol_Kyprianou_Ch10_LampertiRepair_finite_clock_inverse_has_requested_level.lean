-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_clock_inverse_has_requested_level
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:49:21.373019+00:00
-- url     : https://prove2.me/submissions/550b7155-7c75-4ea7-b8dc-c5a5bd67feb1

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : Time → Mass) (u : Mass) (a : Time)
    (hM : Monotone A) (h0 : A 0 ≤ u)
    (hI : Clock.inverse A u = (a : Mass)) (hC : ContinuousAt A a) :
    A a = u := by
  let S : Set Mass := {r | r ≠ ⊤ ∧ u < A r.toNNReal}
  have hI' : sInf S = (a : Mass) := hI
  apply le_antisymm
  · by_contra! h
    have ha : 0 < a := by
      by_contra! h0'
      have e : a = 0 := le_antisymm h0' zero_le
      exact h.not_ge (e.symm ▸ h0)
    have hL : (𝓝[Set.Iio a] a).NeBot := nhdsWithin_Iio_neBot' ⟨0,ha⟩ le_rfl
    have hz : ∀ᶠ z in 𝓝[Set.Iio a] a, u < A z :=
      hC.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds h)
    obtain ⟨z,hzA,hza⟩ := (hz.and self_mem_nhdsWithin).exists
    have hLe : (a : Mass) ≤ (z : Mass) := hI' ▸ sInf_le (show (z : Mass) ∈ S from
      ⟨ENNReal.coe_ne_top,by simpa using hzA⟩)
    exact hza.not_ge (ENNReal.coe_le_coe.mp hLe)
  · by_contra! h
    have hR : ∀ᶠ z in 𝓝[Set.Ioi a] a, A z < u :=
      hC.continuousWithinAt.tendsto.eventually (Iio_mem_nhds h)
    obtain ⟨b,hb,hba⟩ := (hR.and self_mem_nhdsWithin).exists
    have hb' : (a : Mass) < (b : Mass) := ENNReal.coe_lt_coe.mpr hba
    obtain ⟨z,hz,hzb⟩ := sInf_lt_iff.mp (hI'.symm ▸ hb')
    have hz' : z.toNNReal ≤ b := ENNReal.coe_le_coe.mp (by rw [ENNReal.coe_toNNReal hz.1]; exact hzb.le)
    exact hz.2.not_ge ((hM hz').trans hb.le)
