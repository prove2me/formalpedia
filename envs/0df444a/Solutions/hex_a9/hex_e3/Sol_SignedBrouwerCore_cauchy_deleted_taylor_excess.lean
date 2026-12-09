-- Prove2me | solution 1 for SignedBrouwerCore.cauchy_deleted_taylor_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:39:21.491532+00:00
-- url     : https://prove2.me/submissions/370f8bf0-20f1-4cba-9bf9-6a869819fa61

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7
import Theorems.hex_96.hex_89.Thm_SignedBrouwerCore_signed_complete_excess_algebra

open SignedBrouwerCore

theorem solution (k r q : Nat) (hk : 1 ≤ k) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    2 * (k * (k + r - 1 + q)) + r * (r - 1) =
      (k + r) * (k + r - 1) + k * (k + 1) + 2 * (k * (q - 1)) := by
  have halg := signed_complete_excess_algebra k r hk hr
  have hq1 : k * (q - 1) + k = k * q := by
    have : k * (q - 1) + k * 1 = k * ((q - 1) + 1) := (Nat.mul_add k (q - 1) 1).symm
    rw [Nat.mul_one, Nat.sub_add_cancel hq] at this
    exact this
  have hexp : 2 * (k * (k + r - 1 + q)) = 2 * k * (k + r - 1) + 2 * (k * q) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
  omega
