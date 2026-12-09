-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm3_odd_coprime_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:59:59.274479+00:00
-- url     : https://prove2.me/submissions/f6eb42fc-4b88-4cda-bf30-36d4da188f00

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (m : Int) :
    Int.gcd (2 * m + 1) 2 = 1 := by
  have hdiv : ((Int.gcd (2 * m + 1) 2 : Nat) : Int) ∣ (2 : Int) :=
    Int.gcd_dvd_right (2 * m + 1) 2
  have hdiv2 : ((Int.gcd (2 * m + 1) 2 : Nat) : Int) ∣ (2 * m + 1) :=
    Int.gcd_dvd_left (2 * m + 1) 2
  have hnat : Int.gcd (2 * m + 1) 2 ∣ 2 := Int.ofNat_dvd.mp hdiv
  have hle : Int.gcd (2 * m + 1) 2 <= 2 := Nat.le_of_dvd (by decide) hnat
  have hne0 : Int.gcd (2 * m + 1) 2 ≠ 0 := by
    intro hz
    have h2z := (Int.gcd_eq_zero_iff.mp hz).2
    omega
  have hne2 : Int.gcd (2 * m + 1) 2 ≠ 2 := by
    intro h2
    rw [h2] at hdiv2
    rcases hdiv2 with ⟨q, hq⟩
    omega
  omega
