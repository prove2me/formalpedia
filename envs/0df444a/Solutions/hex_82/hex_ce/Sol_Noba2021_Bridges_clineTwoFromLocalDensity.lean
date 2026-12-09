-- Prove2me | solution 1 for Noba2021.Bridges.clineTwoFromLocalDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:03:49.827693+00:00
-- url     : https://prove2.me/submissions/d90fe4cd-843b-496a-b0ba-47b919429845

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f2.hex_ba.Thm_Noba2021_Bridges_densityFromLocalLipschitz
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (h1 : Cline1 f d)
    (hd : LocallyLipschitzOn (Ioi 0) d) (hI : ∀ x y, IntervalIntegrable d volume x y)
    (hprim : ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) :
    Cline2 f d (deriv d) := by
  have hc : ContinuousOn d (Ioi 0) := hd.continuousOn
  refine ⟨h1,hc,?_,Noba2021.Bridges.densityFromLocalLipschitz d hd⟩
  intro x hx
  have he (z : ℝ) : f z = f x+∫ u in x..z, d u := by
    rcases le_total x z with h|h
    · linarith [hprim _ _ h]
    · rw [intervalIntegral.integral_symm]
      linarith [hprim _ _ h]
  have hC : ContinuousAt d x := (hc x hx).continuousAt (Ioi_mem_nhds hx)
  have hD := intervalIntegral.integral_hasDerivAt_right (hI x x)
    h1.2.1.1.stronglyMeasurable.stronglyMeasurableAtFilter hC
  rw [show f = (fun z => f x+∫ u in x..z, d u) from funext he]
  exact hD.const_add (f x)
