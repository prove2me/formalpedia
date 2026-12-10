-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_cyclic_shift_super_totient_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:13:22.858647+00:00
-- url     : https://prove2.me/submissions/16595391-fe33-4efd-8031-1fe14a67a127

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S
import Theorems.hex_7e.hex_13.Thm_GoodSlopesFiniteRingsCore_pow_strict_mono_base

open GoodSlopesFiniteRingsCore

theorem solution (q k : Nat) (hq : 2 ≤ q) (hk : 2 ≤ k) :
    (q - 1) ^ k + (q - 1) ^ (k - 1) < q ^ k := by
  generalize hm : k - 1 = m
  have hk1 : k = m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  rw [hk1, Nat.pow_succ, Nat.pow_succ]
  have hfac : (q - 1) ^ m * (q - 1) + (q - 1) ^ m = q * (q - 1) ^ m := by
    have h1 : (q - 1) ^ m * (q - 1) + (q - 1) ^ m = (q - 1) ^ m * ((q - 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mul_comm]
  rw [hfac, Nat.mul_comm (q ^ m) q]
  have hlt : (q - 1) ^ m < q ^ m :=
    pow_strict_mono_base (q - 1) q m (by omega) hm1
  exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
