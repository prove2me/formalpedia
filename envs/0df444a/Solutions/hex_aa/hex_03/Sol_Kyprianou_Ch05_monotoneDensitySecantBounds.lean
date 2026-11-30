-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensitySecantBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:36:51.815065+00:00
-- url     : https://prove2.me/submissions/bcd07c85-e44a-4310-959d-3c2604acf574

import Mathlib
import Theorems.hex_f9.hex_db.Thm_Kyprianou_Ch05_densityIntervalMassDifference
import Theorems.hex_9e.hex_95.Thm_Kyprianou_Ch05_densityIntervalConstantBounds
open MeasureTheory Set
open scoped ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- The density at the centre lies between its neighbouring averages. -/
theorem solution (U : Measure Real) (u : Real → Real) (a x b : Real)
    (ha : 0 ≤ a) (hax : a < x) (hxb : x < b)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z => ENNReal.ofReal (u z)))
    (hNonnegative : ∀ z : Real, 0 ≤ z → 0 ≤ u z)
    (hLocallyFinite : ∀ z : Real, U (Icc 0 z) < ⊤)
    (hm : MonotoneOn u (Icc a b) ∨ AntitoneOn u (Icc a b)) :
    min (((U (Icc 0 x)).toReal - (U (Icc 0 a)).toReal)/(x-a))
      (((U (Icc 0 b)).toReal - (U (Icc 0 x)).toReal)/(b-x)) ≤ u x ∧
    u x ≤ max (((U (Icc 0 x)).toReal - (U (Icc 0 a)).toReal)/(x-a))
      (((U (Icc 0 b)).toReal - (U (Icc 0 x)).toReal)/(b-x)) := by
  have hx := ha.trans hax.le
  rw [densityIntervalMassDifference U a x ha hax.le (hLocallyFinite x),
    densityIntervalMassDifference U x b hx hxb.le (hLocallyFinite b)]
  have hsa : Ioc a x ⊆ Icc 0 x := fun _ hz => ⟨ha.trans hz.1.le,hz.2⟩
  have hfa : U (Ioc a x) < ⊤ :=
    (measure_mono hsa).trans_lt (hLocallyFinite x)
  have hsb : Ioc x b ⊆ Icc 0 b := fun _ hz => ⟨hx.trans hz.1.le,hz.2⟩
  have hfb : U (Ioc x b) < ⊤ :=
    (measure_mono hsb).trans_lt (hLocallyFinite b)
  have hia : a ∈ Icc a b := ⟨le_rfl,hax.le.trans hxb.le⟩
  have hix : x ∈ Icc a b := ⟨hax.le,hxb.le⟩
  have hib : b ∈ Icc a b := ⟨hax.le.trans hxb.le,le_rfl⟩
  rcases hm with hm|hm
  · have hl := densityIntervalConstantBounds U u a x (u a) (u x) ha hax.le
      (hNonnegative a ha) (hNonnegative x hx) hDensity hfa
      (fun z hz => ⟨hm hia ⟨hz.1.le,hz.2.trans hxb.le⟩ hz.1.le,
        hm ⟨hz.1.le,hz.2.trans hxb.le⟩ hix hz.2⟩)
    have hh := densityIntervalConstantBounds U u x b (u x) (u b) hx hxb.le
      (hNonnegative x hx) (hNonnegative b (hx.trans hxb.le)) hDensity hfb
      (fun z hz => ⟨hm hix ⟨hax.le.trans hz.1.le,hz.2⟩ hz.1.le,
        hm ⟨hax.le.trans hz.1.le,hz.2⟩ hib hz.2⟩)
    exact ⟨(min_le_left _ _).trans ((div_le_iff₀ (sub_pos.mpr hax)).mpr hl.2),
      ((le_div_iff₀ (sub_pos.mpr hxb)).mpr hh.1).trans (le_max_right _ _)⟩
  · have hl := densityIntervalConstantBounds U u a x (u x) (u a) ha hax.le
      (hNonnegative x hx) (hNonnegative a ha) hDensity hfa
      (fun z hz => ⟨hm ⟨hz.1.le,hz.2.trans hxb.le⟩ hix hz.2,
        hm hia ⟨hz.1.le,hz.2.trans hxb.le⟩ hz.1.le⟩)
    have hh := densityIntervalConstantBounds U u x b (u b) (u x) hx hxb.le
      (hNonnegative b (hx.trans hxb.le)) (hNonnegative x hx) hDensity hfb
      (fun z hz => ⟨hm ⟨hax.le.trans hz.1.le,hz.2⟩ hib hz.2,
        hm hix ⟨hax.le.trans hz.1.le,hz.2⟩ hz.1.le⟩)
    exact ⟨(min_le_right _ _).trans ((div_le_iff₀ (sub_pos.mpr hxb)).mpr hh.2),
      ((le_div_iff₀ (sub_pos.mpr hax)).mpr hl.1).trans (le_max_left _ _)⟩
