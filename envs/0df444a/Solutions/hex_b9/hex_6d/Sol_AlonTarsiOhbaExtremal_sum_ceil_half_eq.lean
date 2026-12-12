-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.sum_ceil_half_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:47:40.505762+00:00
-- url     : https://prove2.me/submissions/db4f8c4b-3cc6-4f33-906f-3932fa82a051

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (xs : List Nat) :
    (xs.map (fun x => (x + 2) / 2)).sum = (xs.map (· / 2)).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega
