-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.zeroClockFromEarlySignOscillation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:43.473706+00:00
-- url     : https://prove2.me/submissions/4628b278-6524-4547-ac1a-70c3d03fc9d8

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

private theorem upper_contact
    (f ell : ℝ≥0 → ℝ) (r a : ℝ≥0) (hr : f r < 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (ha : sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u} = (a : WithTop ℝ≥0)) :
    r < a ∧ f a = 0 := by
  let U : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u}
  change sInf U = _ at ha
  have hra : r ≤ a := by
    have h : (r : WithTop ℝ≥0) ≤ sInf U := by
      apply le_sInf
      rintro t ⟨u, hu, rfl, hfu⟩
      exact WithTop.coe_le_coe.mpr hu.le
    rw [ha] at h
    exact WithTop.coe_le_coe.mp h
  have hmin (t : ℝ≥0) (ht : r < t) (hpos : 0 < f t) : a ≤ t := by
    have h := sInf_le (s := U) (show (t : WithTop ℝ≥0) ∈ U from ⟨t, ht, rfl, hpos⟩)
    rwa [ha, WithTop.coe_le_coe] at h
  have hNear (e : ℝ≥0) (he : 0 < e) :
      ∃ t : ℝ≥0, a ≤ t ∧ t < a + e ∧ 0 < f t := by
    have hlt : sInf U < ((a + e : ℝ≥0) : WithTop ℝ≥0) := by
      rw [ha, WithTop.coe_lt_coe]
      exact lt_add_of_pos_right a he
    obtain ⟨t, ht, htt⟩ := sInf_lt_iff.mp hlt
    obtain ⟨u, hu, rfl, hpos⟩ := ht
    exact ⟨u, hmin u hu hpos, WithTop.coe_lt_coe.mp htt, hpos⟩
  have hfa : 0 ≤ f a := by
    by_contra! hn
    obtain ⟨δ, hδ, hb⟩ :=
      Metric.continuousWithinAt_iff.mp (hRight a) (-f a) (neg_pos.mpr hn)
    let e : ℝ≥0 := ⟨δ, hδ.le⟩
    obtain ⟨t, hat, hte, htp⟩ := hNear e hδ
    have htD : dist t a < δ := by
      change dist (t : ℝ) (a : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat))]
      have htmp : (t : ℝ) < (a : ℝ) + δ := by exact_mod_cast hte
      linarith
    have hfD := hb (show t ∈ Ici a from hat) htD
    rw [Real.dist_eq] at hfD
    linarith [(abs_lt.mp hfD).2]
  have hra' : r < a := lt_of_le_of_ne hra (by
    intro h
    subst a
    exact (not_lt.mpr hfa) hr)
  have ha0 : 0 < a := zero_le.trans_lt hra'
  have : NeBot (𝓝[<] a) := nhdsLT_neBot_of_exists_lt ⟨r, hra'⟩
  have hella : ell a ≤ 0 := by
    apply le_of_tendsto (hLeft a ha0)
    filter_upwards [Ioo_mem_nhdsLT hra'] with t ht
    exact le_of_not_gt (fun hpos => (not_le.mpr ht.2) (hmin t ht.1 hpos))
  exact ⟨hra', le_antisymm ((hNoPos a ha0).trans hella) hfa⟩

/-- For a right-continuous path with left limits and no upward jumps,
    sign oscillation arbitrarily close to zero yields positive-time zeros
    arbitrarily close to zero. -/
theorem solution
    (f ell : ℝ≥0 → ℝ)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hNeg : ∀ e : ℝ≥0, 0 < e → ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ f t < 0)
    (hPos : ∀ e : ℝ≥0, 0 < e → ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ 0 < f t) :
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u = 0} = (0 : WithTop ℝ≥0) := by
  let A : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u = 0}
  have hNear (e : ℝ≥0) (he : 0 < e) :
      ∃ s : ℝ≥0, 0 < s ∧ s < e ∧ (s : WithTop ℝ≥0) ∈ A := by
    obtain ⟨t, ht, hte, hft⟩ := hPos e he
    obtain ⟨r, hr, hrt, hfr⟩ := hNeg t ht
    let U : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
      r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u}
    have hUt : sInf U ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t,hrt,rfl,hft⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (hUt.trans_lt (WithTop.coe_lt_top t)).ne
    have hat : a ≤ t := WithTop.coe_le_coe.mp (ha ▸ hUt)
    have hc := upper_contact f ell r a hfr hRight hLeft hNoPos ha.symm
    exact ⟨a, hr.trans hc.1, hat.trans_lt hte, ⟨a,hr.trans hc.1,rfl,hc.2⟩⟩
  change sInf A = 0
  apply le_antisymm _ (show (0 : WithTop ℝ≥0) ≤ sInf A from bot_le)
  by_contra! h
  obtain ⟨t, ht, _, htA⟩ := hNear 1 zero_lt_one
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    ((sInf_le htA).trans_lt (WithTop.coe_lt_top t)).ne
  have ha0 : 0 < a := WithTop.coe_lt_coe.mp (h.trans_eq ha.symm)
  obtain ⟨s, _, hsa, hsA⟩ := hNear a ha0
  exact (not_le.mpr (WithTop.coe_lt_coe.mpr hsa)) (ha ▸ sInf_le hsA)
