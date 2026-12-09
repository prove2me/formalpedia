-- Prove2me | solution 1 for CutRankHarsanyiExt.allNonneg_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:57:36.767692+00:00
-- url     : https://prove2.me/submissions/5abf3ff8-0e69-42e2-a94f-38d55bb046b3

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution : ∀ l : List Int, AllNonneg l → 0 ≤ sumInt l
  | [], _ => Int.le_refl 0
  | _ :: xs, ⟨hx, hxs⟩ => by
      have ih := solution xs hxs
      simp only [sumInt]
      omega
