-- Prove2me | solution 1 for SimplicialHodgeSNFCore.cross_k2_g3_div_top
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:12:10.102419+00:00
-- url     : https://prove2.me/submissions/76941a95-40e3-4d96-802b-3040bd61527e

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (s : Nat) :
    Nat.gcd 3 (2 * s) ∣ s * (2 * s + 6) := by
  have h3 : Nat.gcd 3 (2 * s) ∣ 3 := Nat.gcd_dvd_left 3 (2 * s)
  have h2s : Nat.gcd 3 (2 * s) ∣ 2 * s := Nat.gcd_dvd_right 3 (2 * s)
  have h6 : Nat.gcd 3 (2 * s) ∣ 6 := Nat.dvd_trans h3 ⟨2, by decide⟩
  have hsum : Nat.gcd 3 (2 * s) ∣ (2 * s + 6) := Nat.dvd_add h2s h6
  exact Nat.dvd_trans hsum (Nat.dvd_mul_left (2 * s + 6) s)
