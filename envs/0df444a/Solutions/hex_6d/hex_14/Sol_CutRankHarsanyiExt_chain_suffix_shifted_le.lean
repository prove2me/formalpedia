-- Prove2me | solution 1 for CutRankHarsanyiExt.chain_suffix_shifted_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:59:06.402403+00:00
-- url     : https://prove2.me/submissions/54eb88c6-da40-422a-9598-7edc3d5be1f8

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS
import Theorems.hex_78.hex_6a.Thm_CutRankHarsanyiExt_takeSum_nil

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution :
    ∀ (r : Nat) (x y : List Int), ChainInterlace x y →
      sumInt x - takeSum (r + 1) x ≤ sumInt y - takeSum r y
  | 0, [], [], _ => Int.le_refl 0
  | 0, [_], [_], ⟨hy0, _⟩ => by
      simp only [sumInt, takeSum]
      omega
  | 0, x1 :: x2 :: xs, y1 :: y2 :: ys, ⟨_, hx2y1, hrest⟩ => by
      have ih := solution 0 (x2 :: xs) (y2 :: ys) hrest
      simp only [sumInt, takeSum] at ih ⊢
      omega
  | r + 1, [], [], _ => Int.le_refl 0
  | r + 1, [_], [_], ⟨hy0, _⟩ => by
      simp only [sumInt, takeSum, takeSum_nil]
      omega
  | r + 1, _ :: x2 :: xs, _ :: y2 :: ys, ⟨_, _, hrest⟩ => by
      have ih := solution r (x2 :: xs) (y2 :: ys) hrest
      simp only [sumInt, takeSum] at ih ⊢
      omega
  | _, [], _ :: _, h => False.elim h
  | _, [_], [], h => False.elim h
  | _, _ :: _ :: _, [], h => False.elim h
  | _, [_], _ :: _ :: _, h => False.elim h
  | _, _ :: _ :: _, [_], h => False.elim h
