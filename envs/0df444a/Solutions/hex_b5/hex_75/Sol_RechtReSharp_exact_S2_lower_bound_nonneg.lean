-- Prove2me | solution 1 for RechtReSharp.exact_S2_lower_bound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:43:52.873012+00:00
-- url     : https://prove2.me/submissions/82da1778-cdfc-47d8-9ab2-2d93c22f1b7d

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_14.hex_58.Thm_RechtReSharp_exact_S2_lower_bound_identity

open RechtReSharp

theorem solution (k : Nat) (n : Int) (hk : 2 <= k) (hn : (k : Int) <= n) :
    B2 k n * powSum 1 k * powSum 1 k <= B1 k n * B1 k n * powSum 2 k := by
  have hid := exact_S2_lower_bound_identity k n
  have hk0 : (0 : Int) <= (k : Int) := Int.natCast_nonneg k
  have hk1 : (0 : Int) <= (k : Int) - 1 := by omega
  have hk2 : (0 : Int) <= (k : Int) - 2 := by omega
  have hkp : (0 : Int) <= (k : Int) + 1 := by omega
  have hlin : (0 : Int) <= 15 * n - 14 * (k : Int) + 7 := by omega
  have hp1 : 0 <= (k : Int) * (k : Int) * (k : Int) := Int.mul_nonneg (Int.mul_nonneg hk0 hk0) hk0
  have hp2 : 0 <= ((k : Int) - 1) * ((k : Int) - 1) * ((k : Int) - 1) :=
    Int.mul_nonneg (Int.mul_nonneg hk1 hk1) hk1
  have hp3 : 0 <= ((k : Int) - 2) * ((k : Int) + 1) := Int.mul_nonneg hk2 hkp
  have ha := Int.mul_nonneg hp1 hp2
  have hb := Int.mul_nonneg ha hp3
  have hc := Int.mul_nonneg hb hlin
  have hassoc : (k : Int) * (k : Int) * (k : Int) *
      ((k : Int) - 1) * ((k : Int) - 1) * ((k : Int) - 1) *
      ((k : Int) - 2) * ((k : Int) + 1) * (15 * n - 14 * (k : Int) + 7) =
      (((k : Int) * (k : Int) * (k : Int)) * (((k : Int) - 1) * ((k : Int) - 1) * ((k : Int) - 1))) *
      (((k : Int) - 2) * ((k : Int) + 1)) * (15 * n - 14 * (k : Int) + 7) := by grind
  omega
