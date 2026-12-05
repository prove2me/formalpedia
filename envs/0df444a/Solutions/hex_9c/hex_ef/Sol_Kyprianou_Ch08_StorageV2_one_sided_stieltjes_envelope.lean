-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.one_sided_stieltjes_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:17:35.542311+00:00
-- url     : https://prove2.me/submissions/7e8d5bce-172e-4d5d-9b75-183bd58724c8

import Mathlib.MeasureTheory.Measure.Stieltjes

set_option autoImplicit false

open MeasureTheory Set Function
open scoped ENNReal

theorem solution (R : StieltjesFunction ℝ) (f : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (h0 : R 0 = 0) (hmajor : ∀ s ∈ Icc 0 T, f s ≤ R s)
    (hcontact : R.measure {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ f s < R s} = 0) :
    R T = max 0 (sSup (f '' Icc 0 T)) := by
  let B := max 0 (sSup (f '' Icc 0 T))
  let E := {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ f s < R s}
  have hB0 : 0 ≤ B := le_max_left _ _
  have hBd : BddAbove (f '' Icc 0 T) :=
    ⟨R T, by rintro _ ⟨s, hs, rfl⟩; exact (hmajor s hs).trans (R.mono hs.2)⟩
  have hBt : B ≤ R T := max_le (h0 ▸ R.mono hT)
    (csSup_le ((nonempty_Icc.mpr hT).image f)
      (by rintro _ ⟨s, hs, rfl⟩; exact (hmajor s hs).trans (R.mono hs.2)))
  have hfB {s : ℝ} (hs : s ∈ Icc 0 T) : f s ≤ B :=
    (le_csSup hBd (mem_image_of_mem _ hs)).trans (le_max_right _ _)
  refine le_antisymm ?_ hBt
  by_contra! hh
  let K := {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ R s ≤ B}
  have hne : K.Nonempty := ⟨0, le_rfl, hT, h0.symm ▸ hB0⟩
  have hb : BddAbove K := ⟨T, fun _ hs => hs.2.1⟩
  let p := sSup K
  have hp0 : 0 ≤ p := le_csSup hb ⟨le_rfl, hT, h0.symm ▸ hB0⟩
  have hpt : p ≤ T := csSup_le hne (fun _ hs => hs.2.1)
  have hi : Ioc p T ⊆ E := by
    intro s hs
    have hs0 := hp0.trans hs.1.le
    have hR : B < R s := by
      by_contra! hc
      exact hs.1.not_ge (le_csSup hb ⟨hs0, hs.2, hc⟩)
    exact ⟨hs0, hs.2, (hfB ⟨hs0, hs.2⟩).trans_lt hR⟩
  have hm := measure_mono (μ := R.measure) hi
  rw [show R.measure E = 0 from hcontact, R.measure_Ioc] at hm
  have hRt : R T = R p := le_antisymm
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hm))) (R.mono hpt)
  have hpB : B < R p := hRt ▸ hh
  have hpE : p ∈ E := ⟨hp0, hpt, (hfB ⟨hp0, hpt⟩).trans_lt hpB⟩
  have hmp := measure_mono (μ := R.measure) (singleton_subset_iff.mpr hpE)
  rw [show R.measure E = 0 from hcontact, R.measure_singleton] at hmp
  have hRp : R p = leftLim R p := le_antisymm
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hmp)))
    (R.mono.leftLim_le le_rfl)
  have hlim : leftLim R p ≤ B := by
    rw [R.mono.leftLim_eq_sSup]
    refine csSup_le ((nonempty_Iio (a := p)).image R) ?_
    rintro _ ⟨v, (hv : v < p), rfl⟩
    obtain ⟨r, hr, hvr⟩ := exists_lt_of_lt_csSup hne hv
    exact (R.mono hvr.le).trans hr.2.2
  exact hpB.not_ge (hRp ▸ hlim)
