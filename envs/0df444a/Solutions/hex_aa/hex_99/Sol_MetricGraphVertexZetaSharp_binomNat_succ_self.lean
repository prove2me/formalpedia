-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.binomNat_succ_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:24:59.02149+00:00
-- url     : https://prove2.me/submissions/372236ee-5a51-4141-9b6d-60041a16f256

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution : ∀ n : Nat, binomNat (n + 1) n = n + 1 := by
  intro n
  induction n with
  | zero => simp [binomNat]
  | succ k ih =>
    show binomNat (k+1) k + binomNat (k+1) (k+1) = k + 1 + 1
    have h : ∀ m, binomNat m m = 1 := by
      intro m; induction m with
      | zero => simp [binomNat]
      | succ j ihj =>
        show binomNat j j + binomNat j (j+1) = 1
        have : ∀ m k, m < k → binomNat m k = 0 := by
          intro m; induction m with
          | zero => intro k hk; cases k with
            | zero => omega
            | succ _ => simp [binomNat]
          | succ a iha => intro k hk; cases k with
            | zero => omega
            | succ b => show binomNat a b + binomNat a (b+1) = 0; rw [iha b (by omega), iha (b+1) (by omega)]
        rw [ihj, this j (j+1) (by omega)]
    rw [ih, h]
