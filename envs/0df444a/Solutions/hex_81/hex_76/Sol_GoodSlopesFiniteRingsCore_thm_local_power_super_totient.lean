-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_local_power_super_totient
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:13:39.593846+00:00
-- url     : https://prove2.me/submissions/b87f84dc-ae8c-49f0-a142-da59c52954fe

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S
import Theorems.hex_98.hex_03.Thm_GoodSlopesFiniteRingsCore_thm_cyclic_shift_super_totient_strict

open GoodSlopesFiniteRingsCore

theorem solution (q M k : Nat) (hq : 2 ≤ q) (hM : 1 ≤ M) (hk : 2 ≤ k) :
    M ^ k * (q - 1) ^ k < M ^ k * (q ^ k - (q - 1) ^ (k - 1)) := by
  have hstrict := thm_cyclic_shift_super_totient_strict q k hq hk
  have hsub : (q - 1) ^ k < q ^ k - (q - 1) ^ (k - 1) := by omega
  have hMk : 0 < M ^ k := Nat.pow_pos hM
  exact Nat.mul_lt_mul_of_pos_left hsub hMk
