-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.binomNat_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:25:46.451686+00:00
-- url     : https://prove2.me/submissions/88abea21-7cbd-4df1-82ad-f2ca2219d4e1

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution : ∀ n k : Nat, k <= n → binomNat n k >= 1 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    rw [this]; decide
  | succ n' ih =>
    intro k hk
    cases k with
    | zero => simp only [binomNat]; omega
    | succ k' =>
      simp only [binomNat]
      have h1 : binomNat n' k' >= 1 := ih k' (by omega)
      omega
