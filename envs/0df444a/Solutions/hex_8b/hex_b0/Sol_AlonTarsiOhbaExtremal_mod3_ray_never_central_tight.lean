-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.mod3_ray_never_central_tight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:50:00.512155+00:00
-- url     : https://prove2.me/submissions/277b2ae8-a3aa-4219-b5b4-dc907cf18d2f

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (a c : Nat) (ha : a % 3 ≠ 0) :
    ((a * (2 * a) + 1) + (a * c + 1) + ((2 * a) * c + 1)) % 3 = 2 := by
  have h1 : a * (2 * a) = 2 * (a * a) := by
    rw [← Nat.mul_assoc a 2 a, Nat.mul_comm a 2, Nat.mul_assoc 2 a a]
  have h2 : a * c + 2 * a * c = 3 * (a * c) := by
    rw [Nat.mul_assoc 2 a c]
    omega
  have ha12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have haa : (a * a) % 3 = 1 := by
    rw [Nat.mul_mod]
    cases ha12 with
    | inl h => rw [h]
    | inr h => rw [h]
  rw [h1]
  have hsum : 2 * (a * a) + 1 + (a * c + 1) + (2 * a * c + 1) = 2 * (a * a) + 3 * (a * c) + 3 := by
    omega
  rw [hsum]
  omega
