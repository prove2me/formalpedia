-- Prove2me | solution 1 for YMStringTension.rrColor_doubles
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:50:49.11188+00:00
-- url     : https://prove2.me/submissions/a33204ac-d449-4107-a1cc-b27ba847f221

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R
import Theorems.hex_2e.hex_59.Thm_YMStringTension_two_mul_d_mod

open YMStringTension

theorem solution (d a b : Nat) (hd : d >= 2) :
    (2 * ((d * (a + b)) % (2 * d - 1))) % (2 * d - 1) = (a + b) % (2 * d - 1) := by
  let m := 2 * d - 1
  have h2d : (2 * d) % m = 1 := two_mul_d_mod d hd
  have step1 : (2 * ((d * (a + b)) % m)) % m = (2 * (d * (a + b))) % m := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [step1]
  have step2 : 2 * (d * (a + b)) = (2 * d) * (a + b) := by
    rw [Nat.mul_assoc]
  rw [step2, Nat.mul_mod, h2d, Nat.one_mul, Nat.mod_mod]
