-- Prove2me | solution 1 for UnionClosedWojcik.sumPow2_supporting_line
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:10:30.445649+00:00
-- url     : https://prove2.me/submissions/aedd40f3-a711-4284-a445-1a4a5d4526f2

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_04.hex_bc.Thm_UnionClosedWojcik_pow2_supporting_line

open UnionClosedWojcik in
theorem solution (q : Nat) (ds : List Nat) :
    ds.length * 2 ^ q + sumExp ds * 2 ^ q ≤ sumPow2 ds + (ds.length * q) * 2 ^ q := by
  induction ds with
  | nil => simp [sumExp, sumPow2]
  | cons d rest ih =>
    simp only [List.length_cons, sumExp, sumPow2]
    have hpt := pow2_supporting_line q d
    have h1 : (rest.length + 1) * 2 ^ q = rest.length * 2 ^ q + 2 ^ q := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : (d + sumExp rest) * 2 ^ q = d * 2 ^ q + sumExp rest * 2 ^ q :=
      Nat.add_mul d (sumExp rest) (2 ^ q)
    have h3 : ((rest.length + 1) * q) * 2 ^ q = (rest.length * q) * 2 ^ q + q * 2 ^ q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega
