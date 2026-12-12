-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_slope_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:01:32.285182+00:00
-- url     : https://prove2.me/submissions/db8c5f97-5696-462b-9b1d-e916ee37cfe7

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (k p : Int) :
    p * (k - 2) - 2 * (k - 1) * (p - 1) = (2 * k - 2) - k * p := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
  have h1 : p * k = k * p := Int.mul_comm _ _
  have h2 : 2 * k * p = 2 * (k * p) := Int.mul_assoc _ _ _
  omega
