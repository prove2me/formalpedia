-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.classicalDerivativeMinimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:44.270724+00:00
-- url     : https://prove2.me/submissions/b8b862bd-de7c-4fc0-bd36-7ffd86232413

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e3.hex_01.Thm_AvramDividend_Classical_positive_minimum_or_right_liminf_of_tendsto_atTop
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Semicontinuity.Basic

open Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (hC : ContinuousOn (deriv W) (Ioi 0))
    (hCv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hTop : Tendsto (deriv W) atTop atTop) :
    IsGreatest (classicalMinimisers W) (classicalBarrier W) ∧
      StrictMonoOn (deriv W) (Ioi (classicalBarrier W)) := by
  let f := deriv W
  let S := classicalMinimisers W
  have hD (x : ℝ) (hx : 0 < x) : scaleDeriv W x = (f x : EReal) := by
    simp [scaleDeriv, f, hx.ne']
  have hD0 : scaleDeriv W 0 = Filter.liminf (fun y => (f y : EReal)) (𝓝[>] (0 : ℝ)) := by
    simp [scaleDeriv, derivZeroPlus, f]
  by_cases hExists : ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 < x → f a ≤ f x
  · obtain ⟨a, ha, haMin⟩ := hExists
    have h0 : (f a : EReal) ≤ scaleDeriv W 0 := by
      rw [hD0]
      have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
      exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun y hy => EReal.coe_le_coe_iff.mpr (haMin y hy))
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_atTop.1 hTop) (f a+1))
    let M := max R a
    let K := Icc a M ∩ f ⁻¹' Iic (f a)
    have hK : IsCompact K := by
      exact (hC.mono (show Icc a M ⊆ Ioi 0 from fun x hx => ha.trans_le hx.1)).lowerSemicontinuousOn.isCompact_inter_preimage_Iic
        isCompact_Icc _
    have haK : a ∈ K := ⟨⟨le_rfl, le_max_right _ _⟩, by change f a ≤ f a; exact le_rfl⟩
    obtain ⟨c, hcK, hcmax⟩ := hK.exists_isMaxOn ⟨a,haK⟩ continuous_id.continuousOn
    have hc : 0 < c := ha.trans_le hcK.1.1
    have hfc : f c = f a := le_antisymm hcK.2 (haMin c hc)
    have cS : c ∈ S := by
      refine ⟨hc.le, fun y hy => ?_⟩
      rw [hD c hc, hfc]
      rcases hy.eq_or_lt with rfl | hy'
      · exact h0
      · rw [hD y hy']
        exact EReal.coe_le_coe_iff.mpr (haMin y hy')
    have hG : IsGreatest S c := by
      refine ⟨cS, fun x hx => ?_⟩
      by_cases hxa : x < a
      · exact hxa.le.trans hcK.1.1
      · have hx' : 0 < x := ha.trans_le (le_of_not_gt hxa)
        have hfx : f x ≤ f a := by
          have H := hx.2 a ha.le
          rw [hD x hx', hD a ha] at H
          exact EReal.coe_le_coe_iff.mp H
        have hxM : x ≤ M := by
          by_contra! h
          linarith [hR x ((le_max_left R a).trans h.le)]
        exact hcmax (show x ∈ K from ⟨⟨le_of_not_gt hxa, hxM⟩, hfx⟩)
    have hce : classicalBarrier W = c := hG.csSup_eq
    rw [hce]
    refine ⟨hG, ?_⟩
    intro x hx y hy hxy
    have hx' : 0 < x := hc.trans hx
    have hy' : 0 < y := hx'.trans hxy
    have hfx : f c < f x := by
      have hle : f c ≤ f x := by rw [hfc]; exact haMin x hx'
      refine lt_of_le_of_ne hle ?_
      intro he
      have hxS : x ∈ S := by
        refine ⟨hx'.le, fun z hz => ?_⟩
        rw [hD x hx', ← he, ← hD c hc]
        exact cS.2 z hz
      exact hx.not_ge (hG.2 hxS)
    have hsec := hCv.slope_mono_adjacent (x := c) (y := x) (z := y) hc hy' hx hxy
    have hpos := div_pos (sub_pos.mpr hfx) (sub_pos.mpr hx)
    exact sub_pos.mp (div_pos_iff_of_pos_right (sub_pos.mpr hxy) |>.mp (hpos.trans_le hsec))
  · have hL : ∀ x > 0, scaleDeriv W 0 ≤ (f x : EReal) := by
      rw [hD0]
      exact (positive_minimum_or_right_liminf_of_tendsto_atTop f hC hTop).resolve_left hExists
    have h0S : 0 ∈ S := by
      refine ⟨le_rfl, fun y hy => ?_⟩
      rcases hy.eq_or_lt with rfl | hy'
      · exact le_rfl
      · rw [hD y hy']
        exact hL y hy'
    have hG : IsGreatest S 0 := by
      refine ⟨h0S, fun x hx => ?_⟩
      by_contra! h
      apply hExists
      refine ⟨x, h, fun y hy => EReal.coe_le_coe_iff.mp ?_⟩
      rw [← hD x h, ← hD y hy]
      exact hx.2 y hy.le
    have hc : classicalBarrier W = 0 := hG.csSup_eq
    rw [hc]
    refine ⟨hG, ?_⟩
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hlt : scaleDeriv W 0 < (f x : EReal) := by
      refine lt_of_le_of_ne (hL x hx') ?_
      intro he
      have hxS : x ∈ S := by
        refine ⟨hx'.le, fun z hz => ?_⟩
        rw [hD x hx', ← he]
        exact h0S.2 z hz
      exact hx'.not_ge (hG.2 hxS)
    rw [hD0] at hlt
    have hFreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hEv : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 x := by
      have hLt : Iio x ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hx')
      have hGt : Ioi 0 ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
      change Ioo 0 x ∈ 𝓝[>] (0 : ℝ)
      simpa only [Ioi_inter_Iio] using inter_mem hGt hLt
    obtain ⟨z, hz, hzI⟩ := (hFreq.and_eventually hEv).exists
    have hsec := hCv.slope_mono_adjacent (x := z) (y := x) (z := y) hzI.1 hy' hzI.2 hxy
    have hPos := div_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz)) (sub_pos.mpr hzI.2)
    exact sub_pos.mp (div_pos_iff_of_pos_right (sub_pos.mpr hxy) |>.mp (hPos.trans_le hsec))
