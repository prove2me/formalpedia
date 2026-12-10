-- Prove2me | solution 1 for SinkhornTropicalCore.circulant_L_cycle_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:10:21.205383+00:00
-- url     : https://prove2.me/submissions/caa8617c-b435-4ef4-8b0a-266bc9a97f74

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (d a s c : Int) :
    s * (d * d) - (s * ((d - a) * (d - a) + a * a) + 2 * c * a * (d - a)) =
    2 * a * (d - a) * (s - c) := by
  have hd : d * d = (d - a) * (d - a) + a * a + 2 * (a * (d - a)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a d]; omega
  rw [hd, Int.mul_add]
  have h1 : s * (2 * (a * (d - a))) = 2 * a * (d - a) * s := by
    rw [Int.mul_comm s (2 * (a * (d - a))), Int.mul_assoc 2 a (d - a)]
  have h2 : 2 * c * a * (d - a) = 2 * a * (d - a) * c := by
    rw [Int.mul_assoc 2 c a, Int.mul_comm c a, ← Int.mul_assoc 2 a c,
        Int.mul_assoc (2 * a) c (d - a), Int.mul_comm c (d - a), ← Int.mul_assoc (2 * a) (d - a) c]
  have h3 : 2 * a * (d - a) * (s - c) = 2 * a * (d - a) * s - 2 * a * (d - a) * c :=
    Int.mul_sub (2 * a * (d - a)) s c
  rw [h3]; omega
