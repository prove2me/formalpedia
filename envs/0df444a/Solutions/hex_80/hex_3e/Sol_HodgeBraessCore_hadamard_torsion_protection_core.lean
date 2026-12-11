-- Prove2me | solution 1 for HodgeBraessCore.hadamard_torsion_protection_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:59:24.432074+00:00
-- url     : https://prove2.me/submissions/9021b368-221e-4bde-9ac7-9ace71dec403

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (lam_min det_prime T B P : Int)
    (hlam : 0 < lam_min) (hdet : T * T ≤ det_prime)
    (hprod : det_prime = lam_min * P) (hPB : P ≤ B) :
    T * T ≤ lam_min * B := by
  have h1 : lam_min * P ≤ lam_min * B := Int.mul_le_mul_of_nonneg_left hPB (by omega)
  omega
