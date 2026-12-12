-- Prove2me | solution 4 for HadamardRenyiCore.hermite_quartic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:01:34.304121+00:00
-- url     : https://prove2.me/submissions/5498802c-20db-456f-9d76-5775127e2bf3

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_51.hex_91.Thm_HadamardRenyiCore_hermite_quartic_identity
import Theorems.hex_73.hex_10.Thm_HadamardRenyiCore_sq_nonneg

open HadamardRenyiCore

theorem solution (M b u : Int) (_hM : 0 ≤ M) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    (u * u) * (u * u) ≤ hermiteQuad M b u := by
  have hid := hermite_quartic_identity M b u
  have hsq : 0 ≤ (u - b) * (u - b) := sq_nonneg (u - b)
  have hMu : 0 ≤ M - u := Int.sub_nonneg.mpr huM
  have hsum : 0 ≤ M + u + 2 * b := by omega
  have hprod : 0 ≤ ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) :=
    Int.mul_nonneg hsq (Int.mul_nonneg hMu hsum)
  omega
