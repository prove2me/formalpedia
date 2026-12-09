-- Prove2me | solution 1 for DistanceLaplacianCritical.rooks_transmission_factor_b
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:06:21.219666+00:00
-- url     : https://prove2.me/submissions/183afdf5-86f7-4967-afea-0cbfa7d2b7e4

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (b * (a - 1) + a * (b - 1)) + b = a * (2 * b - 1) := by
  rcases a with _ | a'; · omega
  rcases b with _ | b'; · omega
  have hcomm : b' * a' = a' * b' := Nat.mul_comm b' a'
  have h1 : (b' + 1) * a' + (a' + 1) * b' + (b' + 1) = (a' + 1) * (2 * b' + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.two_mul]
    omega
  have hs1 : a' + 1 - 1 = a' := by omega
  have hs2 : b' + 1 - 1 = b' := by omega
  have hs3 : 2 * (b' + 1) - 1 = 2 * b' + 1 := by omega
  rw [hs1, hs2, hs3]
  exact h1
