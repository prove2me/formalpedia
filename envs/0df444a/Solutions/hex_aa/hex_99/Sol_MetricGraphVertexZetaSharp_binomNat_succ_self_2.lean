-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.binomNat_succ_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:25:35.206614+00:00
-- url     : https://prove2.me/submissions/71197f41-07bf-4bef-80b6-bd64bb0b2a7e

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
import Theorems.hex_44.hex_27.Thm_MetricGraphVertexZetaSharp_binomNat_self

open MetricGraphVertexZetaSharp

theorem solution : ∀ n : Nat, binomNat (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
    have hself : binomNat (n + 1) (n + 1) = 1 := binomNat_self (n + 1)
    have hstep : binomNat (n + 2) (n + 1) = binomNat (n + 1) n + binomNat (n + 1) (n + 1) := rfl
    rw [hstep, solution n, hself]
