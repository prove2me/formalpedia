-- Prove2me | solution 1 for QuditBH.rational_n3_separation_certificate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:16.892108+00:00
-- url     : https://prove2.me/submissions/58cf2287-979c-4889-9676-aa0da219e22f

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let floors : List (Nat × Nat) :=
      [(24, 69), (30, 93), (32, 101),
       (40, 136), (0, 0), (30, 93),
       (18, 47), (40, 136), (24, 69)]
    let sLow : Nat := floors.foldl (fun acc p => acc + p.2) 0
    (floors.all (fun p => p.2 ^ 3 <= p.1 ^ 4)) = true ∧
    (3 * sLow) ^ 3 > 63 ^ 4 * 5 ^ 4 ∧
    (21 : Nat) ^ 2 > 3 * 10 ^ 2 := by
  decide +kernel
