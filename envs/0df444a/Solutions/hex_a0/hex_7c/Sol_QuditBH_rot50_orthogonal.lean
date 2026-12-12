-- Prove2me | solution 1 for QuditBH.rot50_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:23.255515+00:00
-- url     : https://prove2.me/submissions/7ac850f3-a15e-4e5b-ac93-762ee765595a

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    ∀ i j : Fin 3,
      matMul3 (fun a b => rot50 b a) rot50 i.val j.val =
        if i.val = j.val then 2500 else 0 := by
  decide +kernel
