-- Prove2me | solution 1 for DistanceLaplacianCritical.coprime_a_two_a_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:06:54.606151+00:00
-- url     : https://prove2.me/submissions/93b817b5-0e84-47b8-8d1b-c8fcf0534f64

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (a : Nat) (ha : 1 ≤ a) :
    Nat.Coprime a (2 * a - 1) := by
  rcases a with _ | a'; · omega
  have hEq : 2 * (a' + 1) - 1 = a' + (a' + 1) := by omega
  rw [hEq, Nat.Coprime]
  rw [Nat.gcd_add_self_right, Nat.gcd_comm]
  have h2 : a' + 1 = 1 + a' := Nat.add_comm a' 1
  rw [h2, Nat.gcd_add_self_right]
  exact Nat.gcd_one_right a'
