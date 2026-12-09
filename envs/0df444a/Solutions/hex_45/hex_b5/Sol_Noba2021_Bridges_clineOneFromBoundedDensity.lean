-- Prove2me | solution 1 for Noba2021.Bridges.clineOneFromBoundedDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:58:16.244625+00:00
-- url     : https://prove2.me/submissions/933d8815-7997-4f82-a4b7-c13342aa851b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (β : ℝ) (hβ : 0 < β)
    (hf : Continuous f) (hSlopes : Slopes f β) (hd : Antitone d)
    (hB : ∀ x, 1 ≤ d x ∧ d x ≤ β)
    (hprim : ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) : Cline1 f d := by
  refine ⟨hf,⟨hd.measurable,?_,?_⟩,β,|f 0|+1,hβ,by positivity,?_⟩
  · intro x hx
    refine ⟨1,β,zero_lt_one,?_⟩
    intro y hy
    rw [abs_of_nonneg (zero_le_one.trans (hB y).1)]
    exact (hB y).2
  · exact fun x hx y hy hxy => ⟨(hd.antitoneOn _).intervalIntegrable,hprim x y hxy⟩
  · intro x
    have H : |f x-f 0| ≤ β*|x| := by
      rcases le_or_gt 0 x with hx|hx
      · have ho := hSlopes 0 x hx
        rw [abs_of_nonneg hx,abs_of_nonneg (by linarith [ho.1])]
        linarith [ho.2]
      · have ho := hSlopes x 0 hx.le
        rw [abs_of_nonpos hx.le,abs_of_nonpos (by linarith [ho.1])]
        linarith [ho.2]
    have Had := abs_add_le (f x-f 0) (f 0)
    rw [sub_add_cancel] at Had
    linarith
