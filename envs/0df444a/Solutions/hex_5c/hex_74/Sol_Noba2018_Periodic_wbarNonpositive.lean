-- Prove2me | solution 1 for Noba2018.Periodic.wbarNonpositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:22.747005+00:00
-- url     : https://prove2.me/submissions/12cda2db-c2cd-40ef-b78f-b88d25837895

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ) (hV : ∀ s < 0, V s = 0) (x : ℝ) (hx : x ≤ 0) :
    Wbar V x = 0 := by
  unfold Wbar
  rw [intervalIntegral.integral_of_ge hx,integral_Ioc_eq_integral_Ioo]
  have hz : (∫ s in Ioo x (0 : ℝ), V s) = 0 :=
    (setIntegral_congr_fun measurableSet_Ioo (fun s hs => hV s hs.2)).trans (integral_zero ℝ ℝ)
  rw [hz,neg_zero]

#print axioms solution
