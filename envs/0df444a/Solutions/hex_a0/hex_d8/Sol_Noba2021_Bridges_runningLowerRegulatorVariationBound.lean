-- Prove2me | solution 1 for Noba2021.Bridges.runningLowerRegulatorVariationBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:30:02.515002+00:00
-- url     : https://prove2.me/submissions/b165212c-3bc3-4bf2-8249-7f26d9478f4d

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (Y L R D : ℝ → ℝ)
    (hR : ∀ t : ℝ, R t=⨆ u : Iic t, max 0 (L u-Y u))
    (hBound : ∀ t : ℝ, BddAbove (range (fun u : Iic t => max 0 (L u-Y u))))
    (hL : Monotone L) (hD : Monotone D)
    (hY : ∀ s t : ℝ, s≤t → Y s-Y t≤D t-D s)
    (s t : ℝ) (hst : s≤t) :
    R t-R s≤D t-D s+L t-L s := by
  let C := (D t-D s)+(L t-L s)
  have hc : 0≤C := add_nonneg (sub_nonneg.mpr (hD hst)) (sub_nonneg.mpr (hL hst))
  have hs : max 0 (L s-Y s)≤R s := by
    rw [hR s]
    exact le_ciSup (hBound s) ⟨s,mem_Iic.mpr le_rfl⟩
  have hRt : R t≤R s+C := by
    rw [hR t]
    letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
    apply ciSup_le
    intro u
    by_cases h : (u:ℝ) ≤ s
    · have h' : max 0 (L u-Y u)≤R s := by
        rw [hR s]
        exact le_ciSup (hBound s) ⟨u,mem_Iic.mpr h⟩
      exact h'.trans (le_add_of_nonneg_right hc)
    · apply max_le
      · exact add_nonneg ((le_max_left ..).trans hs) hc
      · have hx := hY s u (le_of_not_ge h)
        have hDt := hD (show (u:ℝ) ≤ t from u.2)
        have hLt := hL (show (u:ℝ) ≤ t from u.2)
        have hLo := (le_max_right (0:ℝ) (L s-Y s)).trans hs
        unfold C
        linarith
  unfold C at hRt
  linarith
