-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.binomNat_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:25:42.472561+00:00
-- url     : https://prove2.me/submissions/e4d128a9-4de9-4bc2-b0b8-80dc117f2f60

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution : ∀ n k : Nat, k <= n → binomNat n k >= 1 := by
  intro n; induction n with
  | zero => intro k hk; have : k = 0 := by omega
            subst this; simp [binomNat]
  | succ a iha => intro k hk; cases k with
    | zero => simp [binomNat]
    | succ b =>
      show binomNat a b + binomNat a (b+1) >= 1
      have := iha b (by omega); omega
