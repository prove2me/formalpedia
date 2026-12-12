-- Prove2me | solution 1 for OV82.prime_dvd_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:46:12.589247+00:00
-- url     : https://prove2.me/submissions/1736aeb9-e202-4bbc-8dba-4e0c309bcdef

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_aa.hex_0a.Thm_OV82_prime_dvd_mul

open OV82

theorem solution {p : Nat} {a b : Int} (hp : IsPrime p)
    (hdvd : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hdvd
  rcases prime_dvd_mul hp hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)
