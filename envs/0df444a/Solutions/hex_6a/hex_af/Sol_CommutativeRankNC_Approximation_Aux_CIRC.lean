-- Prove2me | solution 1 for CommutativeRankNC.Approximation.Aux.CIRC
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:55:48.891711+00:00
-- url     : https://prove2.me/submissions/f1ff30e5-b9fa-4534-9365-83222abc654f

import Definitions.hex_2b.hex_ac.Def_CommutativeRankNC_Approximation_L3_Top
open CommutativeRankNC.Approximation in
theorem solution (k : ℕ) (hk : 0 < k) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 3 F ∧
      ∀ (n m : ℕ) (B : Fin m → QMatrix n), ∃ s : ℚ, s ≠ 0 ∧
        EncodesMatrix (booleanEval (F (encodeInput B).length) (encodeInput B))
          (s • iterateMatrix k B (roundSchedule k (encodeInput B).length)) :=
  UC.Top.circ_main (fun N B self WE LE HE nOne Y W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm
      hnx hYx hnc hYc => UC.Out.out_bounded N B self WE LE HE nOne Y W L H hW hL hH hHN hB h2H h2L hWB
      hWm hLm hHm hnx hYx hnc hYc) k hk
