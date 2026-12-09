-- Prove2me | solution 1 for SignedBrouwerCore.signed_complete_excess_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:38:31.216033+00:00
-- url     : https://prove2.me/submissions/85345bb2-2735-4f65-9126-145396aaabf4

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution (k r : Nat) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    2 * k * (k + r - 1) + 2 * k + r * (r - 1) =
      (k + r) * (k + r - 1) + k * (k + 1) := by
  generalize hk' : k - 1 = k'
  generalize hr' : r - 1 = r'
  have hkeq : k = k' + 1 := by omega
  have hreq : r = r' + 1 := by omega
  have hkr : k + r - 1 = k' + r' + 1 := by omega
  rw [hkr, hkeq, hreq]
  have e1 : 2 * (k' + 1) * (k' + r' + 1) =
      2 * (k' * k') + 2 * (k' * r') + 4 * k' + 2 * r' + 2 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have a1 : 2 * (k' * k') = 2 * k' * k' := (Nat.mul_assoc 2 k' k').symm
    have a2 : 2 * (k' * r') = 2 * k' * r' := (Nat.mul_assoc 2 k' r').symm
    omega
  have e2 : (r' + 1) * r' = r' * r' + r' := by
    rw [Nat.add_mul, Nat.one_mul]
  have e3 : (k' + 1 + (r' + 1)) * (k' + r' + 1) =
      k' * k' + 2 * (k' * r') + r' * r' + 3 * k' + 3 * r' + 2 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    have c1 : r' * k' = k' * r' := Nat.mul_comm r' k'
    omega
  have e4 : (k' + 1) * (k' + 1 + 1) = k' * k' + 3 * k' + 2 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  rw [e1, e2, e3, e4]
  omega
