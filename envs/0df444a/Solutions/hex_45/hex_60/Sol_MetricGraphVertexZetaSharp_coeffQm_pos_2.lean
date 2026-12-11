-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.coeffQm_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:28:21.902566+00:00
-- url     : https://prove2.me/submissions/d1e88624-80ac-4ffb-be26-51adfb16324f

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (m k : Nat) (hm : m >= 2) (hk : k <= m - 2) :
    coeffQm m k >= 1 := by
  have bge : ∀ n k : Nat, k <= n → binomNat n k >= 1 := by
    intro n; induction n with
    | zero => intro k hk
              have : k = 0 := by omega
              subst this; simp [binomNat]
    | succ a iha => intro k hk; cases k with
      | zero => simp [binomNat]
      | succ b =>
        show binomNat a b + binomNat a (b+1) >= 1
        have := iha b (by omega); omega
  have h : ∀ j, coeffQmAux m k j >= 1 := by
    intro j; induction j with
    | zero => exact bge _ _ (by omega)
    | succ j ih => show 2 ^ (j+1) * binomNat (2 * m - k - 3 - (j + 1)) (m - 1) + coeffQmAux m k j >= 1; omega
  exact h _
