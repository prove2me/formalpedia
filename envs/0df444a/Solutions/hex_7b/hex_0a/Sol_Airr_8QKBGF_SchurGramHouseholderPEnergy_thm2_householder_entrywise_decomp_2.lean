-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:58:15.536859+00:00
-- url     : https://prove2.me/submissions/96849a74-82d7-494b-b5df-0614312a0761

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (p : Int) :
    (1 - 2 * p) * (1 - 2 * p) = (1 - 4 * p) + 4 * p * p := by
  have h2 : 2 * p * (2 * p) = 4 * (p * p) := by
    have : (2 : Int) * 2 = 4 := rfl
    rw [← this]; ac_rfl
  have h4 : 4 * p * p = 4 * (p * p) := Int.mul_assoc 4 p p
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h2, h4]
  omega
