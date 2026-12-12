-- Prove2me | solution 2 for IsingPottsLadderV4.ladder_exact_z2xz2_block_diagonalization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:47:19.25737+00:00
-- url     : https://prove2.me/submissions/aa8ded6b-7e77-4144-a3ff-87efe68f2dc9

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (x s : Int) (i j : Fin 4) :
    mat4MulEntry (fun r c => symBasis c r) (mat4MulEntry (ladderEntry x s) symBasis) i j =
    ladderBlockDiag x s i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [mat4MulEntry, symBasis, ladderEntry, ladderBlockDiag]; grind
