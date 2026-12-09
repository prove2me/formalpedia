-- Prove2me | solution 1 for CutRankHarsanyiExt.dom_takeSum_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:57:53.350046+00:00
-- url     : https://prove2.me/submissions/f3ef0bd9-c962-4c7e-be4f-39b2c3883300

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution :
    ∀ (k : Nat) (p q : List Int), Dom p q → takeSum k q ≤ takeSum k p
  | 0, _, _, _ => Int.le_refl 0
  | _ + 1, [], [], _ => Int.le_refl 0
  | k + 1, a :: as, b :: bs, ⟨hab, hdom⟩ => by
      have ih := solution k as bs hdom
      simp only [takeSum]
      omega
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h
