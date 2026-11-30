-- Prove2me | solution 2 for ActuarialValuation.annualReserve_after_term
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-09T07:22:35.97098+00:00
-- url     : https://prove2.me/submissions/858f842d-d683-4b27-a6f8-45b3fe98813f

import Mathlib
import Definitions.hex_f7.hex_a8.Def_actuarial_annualProspectiveReserve
import Theorems.hex_38.hex_4c.Thm_ActuarialValuation_annualFutureLoss_after_term
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory
open ActuarialValuation

theorem solution {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → ℕ)
  (hK : Measurable K) (v : ℝ) (n t : ℕ) (b π : ℝ)
  (ht : n ≤ t) :
  annualProspectiveReserve P K v n t b π = 0 := by
  have hz : (fun ω : Ω => annualFutureLoss K v n t b π ω) =
      fun _ => 0 := by
    funext ω
    exact annualFutureLoss_after_term K v n t b π ω ht
  simp [annualProspectiveReserve, hz]
