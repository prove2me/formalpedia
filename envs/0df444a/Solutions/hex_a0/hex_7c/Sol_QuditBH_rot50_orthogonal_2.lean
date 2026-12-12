-- Prove2me | solution 2 for QuditBH.rot50_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:06:13.967831+00:00
-- url     : https://prove2.me/submissions/abdcfe32-f308-4975-96d1-b6f827ad35c8

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution :
    ∀ i j : Fin 3,
      matMul3 (fun a b => rot50 b a) rot50 i.val j.val =
        if i.val = j.val then 2500 else 0 := by
  decide
