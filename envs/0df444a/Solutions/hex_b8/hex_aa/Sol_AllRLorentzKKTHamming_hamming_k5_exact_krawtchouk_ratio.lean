-- Prove2me | solution 1 for AllRLorentzKKTHamming.hamming_k5_exact_krawtchouk_ratio
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:57.777305+00:00
-- url     : https://prove2.me/submissions/66a0da4c-db41-4b0f-ba95-aa6adfe6f3c3

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let k := 5
    let eval (j : Nat) := krawtchoukRow k 4 j
    let tot := (List.range (k + 1)).foldl (fun acc j => acc + binom k j * (eval j) ^ 2) 0
    let sm  := (List.range (k + 1)).foldl (fun acc j =>
      let v := eval j; if v < 0 then acc + binom k j * v ^ 2 else acc) 0
    16 * sm = 9 * tot := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
