-- Prove2me | solution 1 for SimplicialHodgeSNFCore.multipartite_k1_top_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:11:19.554922+00:00
-- url     : https://prove2.me/submissions/ab353d7a-e846-47d9-9ca5-4afb0fe3cc72

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (r m : Nat) (hr : 2 <= r) :
    (r - 2) * m * ((r - 2) * m + m) + m * (2 * ((r - 2) * m + m)) =
      r * (r - 1) * (m * m) := by
  have hc1 : (r - 2) * m + m = (r - 1) * m := by
    have h1 : r - 1 = (r - 2) + 1 := by omega
    rw [h1, Nat.add_mul, Nat.one_mul]
  rw [hc1]
  have hL : (r - 2) * m * ((r - 1) * m) + m * (2 * ((r - 1) * m))
      = ((r - 2) + 2) * (m * ((r - 1) * m)) := by
    rw [Nat.add_mul]
    have hA : (r - 2) * m * ((r - 1) * m) = (r - 2) * (m * ((r - 1) * m)) :=
      Nat.mul_assoc (r - 2) m ((r - 1) * m)
    have hB : m * (2 * ((r - 1) * m)) = 2 * (m * ((r - 1) * m)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
    rw [hA, hB]
  rw [hL]
  have hr2 : (r - 2) + 2 = r := by omega
  rw [hr2]
  calc r * (m * ((r - 1) * m)) = r * ((r - 1) * (m * m)) := by
        rw [← Nat.mul_assoc m (r - 1) m, Nat.mul_comm m (r - 1), Nat.mul_assoc (r - 1) m m]
    _ = r * (r - 1) * (m * m) := by rw [← Nat.mul_assoc]
