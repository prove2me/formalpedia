-- Prove2me | solution 2 for BinaryTrinomials.T08_M_eisenstein_norm_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:10:32.76584+00:00
-- url     : https://prove2.me/submissions/8f92f129-1b3c-4b6a-a9c8-9eb36ea93de6

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_8b.hex_1f.Thm_BinaryTrinomials_pow4_eq_pow2_sq

open BinaryTrinomials

theorem solution (k : Nat) : M_mod k = npow 2 k * npow 2 k + 3 := by
  unfold M_mod
  rw [pow4_eq_pow2_sq k]
