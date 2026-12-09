-- Prove2me | solution 1 for Prove2MeBressoudGoulden.not_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @tbxy09
-- created : 2026-12-09T14:25:51.380318+00:00
-- url     : https://prove2.me/submissions/ef2efeed-040f-4ed8-b9d2-a76396792856

import Theorems.hex_15.hex_38.Thm_Prove2MeBressoudGoulden_coefficient_dip_witness
import Theorems.hex_22.hex_4e.Thm_Prove2MeBressoudGoulden_not_unimodal_of_dip

open Prove2MeBressoudGoulden

theorem solution : ¬ Conjecture := by
  intro conjecture
  obtain ⟨T, a, coeff10, coeff11, coeff12⟩ := coefficient_dip_witness
  have dip_left : (genPoly a (inv T)).coeff 11 < (genPoly a (inv T)).coeff 10 := by
    omega
  have dip_right : (genPoly a (inv T)).coeff 11 < (genPoly a (inv T)).coeff 12 := by
    omega
  exact not_unimodal_of_dip dip_left dip_right (conjecture 5 T a).1
