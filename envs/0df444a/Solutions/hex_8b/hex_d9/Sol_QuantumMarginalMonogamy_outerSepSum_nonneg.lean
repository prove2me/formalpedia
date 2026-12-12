-- Prove2me | solution 1 for QuantumMarginalMonogamy.outerSepSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:10:41.76779+00:00
-- url     : https://prove2.me/submissions/44094c2e-24bf-4f39-a014-18d504fd9a4d

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
import Theorems.hex_13.hex_5d.Thm_QuantumMarginalMonogamy_innerSepSum_nonneg

open QuantumMarginalMonogamy

theorem solution
    (all xs : List (Int × Nat)) (overlapB asymAC : Nat → Nat → Int)
    (hall : ∀ e ∈ all, 0 ≤ e.1)
    (hxs : ∀ e ∈ xs, 0 ≤ e.1)
    (hB : ∀ i j, 0 ≤ overlapB i j)
    (hAC : ∀ i j, 0 ≤ asymAC i j) :
    0 ≤ outerSepSum all overlapB asymAC xs := by
  induction xs with
  | nil => simp [outerSepSum]
  | cons hd tl ih =>
    simp only [outerSepSum]
    have hpk : 0 ≤ hd.1 := hxs hd (List.mem_cons_self ..)
    have hin : 0 ≤ innerSepSum hd.1 hd.2 overlapB asymAC all :=
      innerSepSum_nonneg hd.1 hd.2 overlapB asymAC all hpk hall hB hAC
    have htl : 0 ≤ outerSepSum all overlapB asymAC tl :=
      ih (fun e he => hxs e (List.mem_cons_of_mem hd he))
    omega
