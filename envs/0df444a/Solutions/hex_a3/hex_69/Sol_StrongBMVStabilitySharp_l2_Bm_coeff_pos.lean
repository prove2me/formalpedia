-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_Bm_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:47:44.940901+00:00
-- url     : https://prove2.me/submissions/adbe549c-776f-4f82-8c86-270520da2f42

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m k : Int) (hk : k ≥ 0) (hkm : k ≤ m - 3) :
    bNum m k ≥ 240 := by
  unfold bNum
  have h1 : (k + 1) * (k + 2) ≥ 2 := by
    have h := Int.mul_le_mul (show (1 : Int) ≤ k + 1 by omega) (show (2 : Int) ≤ k + 2 by omega) (by omega) (by omega)
    omega
  have h2 : (k + 1) * (k + 2) * (k + 3) ≥ 6 := by
    have h := Int.mul_le_mul h1 (show (3 : Int) ≤ k + 3 by omega) (by omega) (by omega)
    omega
  have h3 : (k + 1) * (k + 2) * (k + 3) * (k + 4) ≥ 24 := by
    have h := Int.mul_le_mul h2 (show (4 : Int) ≤ k + 4 by omega) (by omega) (by omega)
    omega
  have h4 : 5 * m - 5 - k ≥ 10 := by omega
  have h5 := Int.mul_le_mul h3 h4 (by omega) (by omega)
  omega
