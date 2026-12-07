-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.first_actual_population_endpoint_has_contact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:12:03.560566+00:00
-- url     : https://prove2.me/submissions/db4c2aa7-c562-4cd6-892a-0c364571be92

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution (f : Time → Mass)
    (hR : ∀ t, Tendsto f (𝓝[≥] t) (𝓝 (f t))) :
    let e := sInf {t : Mass | t ≠ ⊤ ∧ (f t.toNNReal = 0 ∨ f t.toNNReal = ⊤)}
    (∀ t : Time, (t : Mass) < e → 0 < f t ∧ f t < ⊤) ∧
      (∀ b : Time, e = (b : Mass) → f b = 0 ∨ f b = ⊤) := by
  let S : Set Mass := {t | t ≠ ⊤ ∧ (f t.toNNReal = 0 ∨ f t.toNNReal = ⊤)}
  let e := sInf S
  have hPre (t : Time) (ht : (t : Mass) < e) : f t ≠ 0 ∧ f t ≠ ⊤ := by
    constructor
    · intro hz
      have H : (t : Mass) ∈ S := ⟨ENNReal.coe_ne_top,Or.inl (by simpa only [ENNReal.toNNReal_coe] using hz)⟩
      exact ht.not_ge (sInf_le H)
    · intro hz
      have H : (t : Mass) ∈ S := ⟨ENNReal.coe_ne_top,Or.inr (by simpa only [ENNReal.toNNReal_coe] using hz)⟩
      exact ht.not_ge (sInf_le H)
  refine ⟨fun t ht => ⟨pos_iff_ne_zero.mpr (hPre t ht).1,lt_top_iff_ne_top.mpr (hPre t ht).2⟩,?_⟩
  intro b hb
  by_contra! h
  have he : f b ∈ Ioo (0 : Mass) ⊤ := ⟨pos_iff_ne_zero.mpr h.1,lt_top_iff_ne_top.mpr h.2⟩
  have hn : f ⁻¹' Ioo (0 : Mass) ⊤ ∈ 𝓝[≥] b :=
    hR b (isOpen_Ioo.mem_nhds he)
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hn
  have hE : sInf S < (c : Mass) := hb.symm ▸ ENNReal.coe_lt_coe.mpr hc
  obtain ⟨v,hv,hv'⟩ := sInf_lt_iff.mp hE
  have hvC := ENNReal.coe_toNNReal hv.1
  have hlo : (b : Mass) ≤ v := hb ▸ (sInf_le hv : e ≤ v)
  have Hv : f v.toNNReal ∈ Ioo (0 : Mass) ⊤ :=
    hc' ⟨ENNReal.coe_le_coe.mp (hvC.symm ▸ hlo),ENNReal.coe_lt_coe.mp (hvC.symm ▸ hv')⟩
  rcases hv.2 with h0 | htop
  · exact Hv.1.ne' h0
  · exact Hv.2.ne htop
