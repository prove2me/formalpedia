-- Prove2me | solution 1 for IsingPottsLadderV4.ladder_exact_z2xz2_block_diagonalization
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:46:38.685852+00:00
-- url     : https://prove2.me/submissions/f882fa09-3add-42f5-956c-cf223187549f

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (x s : Int) (i j : Fin 4) :
    mat4MulEntry (fun r c => symBasis c r) (mat4MulEntry (ladderEntry x s) symBasis) i j =
    ladderBlockDiag x s i j := by
  have four (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases four i with rfl | rfl | rfl | rfl <;>
    rcases four j with rfl | rfl | rfl | rfl <;>
    dsimp [mat4MulEntry, ladderEntry, symBasis, ladderBlockDiag] <;> grind
