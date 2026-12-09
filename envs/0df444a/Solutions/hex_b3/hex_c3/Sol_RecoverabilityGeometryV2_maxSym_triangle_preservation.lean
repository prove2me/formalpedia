-- Prove2me | solution 1 for RecoverabilityGeometryV2.maxSym_triangle_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:49:47.149871+00:00
-- url     : https://prove2.me/submissions/076e355c-081c-4971-9465-9e42713041c5

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (d : Nat -> Nat -> Int)
    (htri : ∀ u v w, d u w <= d u v + d v w) (i j k : Nat) :
    maxSym d i k <= maxSym d i j + maxSym d j k := by
  unfold maxSym
  have h1 := htri i j k
  have h2 := htri k j i
  split <;> split <;> split <;> omega
