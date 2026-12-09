-- Prove2me | solution 1 for CutRankHarsanyiExt.interlacing_lower_convex_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:59:23.072467+00:00
-- url     : https://prove2.me/submissions/207dd4d8-cee2-41ab-9c33-5aaf3fe71e3e

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution :
    ∀ p q : List Int, Dom p q →
      AllNonneg (subList p q) ∧ sumInt (subList p q) = sumInt p - sumInt q
  | [], [], _ => ⟨trivial, rfl⟩
  | a :: as, b :: bs, ⟨hab, hdom⟩ => by
      have ih := solution as bs hdom
      exact ⟨⟨by omega, ih.1⟩, by simp only [subList, sumInt]; omega⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
