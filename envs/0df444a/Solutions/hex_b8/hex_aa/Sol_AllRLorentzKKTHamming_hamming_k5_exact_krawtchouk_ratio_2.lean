-- Prove2me | solution 2 for AllRLorentzKKTHamming.hamming_k5_exact_krawtchouk_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:48:05.360184+00:00
-- url     : https://prove2.me/submissions/fc5f955d-fd2a-4fa8-9f3e-23b5c98d256d

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    let k := 5
    let eval (j : Nat) := krawtchoukRow k 4 j
    let tot := (List.range (k + 1)).foldl (fun acc j => acc + binom k j * (eval j) ^ 2) 0
    let sm  := (List.range (k + 1)).foldl (fun acc j =>
      let v := eval j; if v < 0 then acc + binom k j * v ^ 2 else acc) 0
    16 * sm = 9 * tot := by decide
