-- Prove2me | solution 1 for CanonicalStiefelLieSync.quaternion_noncommutativity_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:21:54.64363+00:00
-- url     : https://prove2.me/submissions/28f03973-a338-4f84-b30e-c7c1ae859aa6

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (w x y z : Int) :
    let u : ZQ := ⟨w, x, y, z⟩
    let s1 := ZQ.add (ZQ.add (ZQ.mul (ZQ.mul q1 u) (ZQ.conj q1))
                             (ZQ.mul (ZQ.mul qi u) (ZQ.conj qi)))
                     (ZQ.add (ZQ.mul (ZQ.mul qj u) (ZQ.conj qj))
                             (ZQ.mul (ZQ.mul qk u) (ZQ.conj qk)))
    let s2 := ZQ.add (ZQ.add (ZQ.mul (ZQ.mul (ZQ.conj q1) u) (ZQ.conj q1))
                             (ZQ.mul (ZQ.mul (ZQ.conj qi) u) (ZQ.conj qi)))
                     (ZQ.add (ZQ.mul (ZQ.mul (ZQ.conj qj) u) (ZQ.conj qj))
                             (ZQ.mul (ZQ.mul (ZQ.conj qk) u) (ZQ.conj qk)))
    s1 = ⟨4 * w, 0, 0, 0⟩ ∧ s2 = ZQ.scale (-2) (ZQ.conj u) := by
  constructor
  · simp only [ZQ.add, ZQ.mul, ZQ.conj, q1, qi, qj, qk]
    congr 1 <;> omega
  · simp only [ZQ.add, ZQ.mul, ZQ.conj, ZQ.scale, q1, qi, qj, qk]
    congr 1 <;> omega
