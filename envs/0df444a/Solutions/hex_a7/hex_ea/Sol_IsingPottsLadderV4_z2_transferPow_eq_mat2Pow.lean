-- Prove2me | solution 1 for IsingPottsLadderV4.z2_transferPow_eq_mat2Pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:43:47.327297+00:00
-- url     : https://prove2.me/submissions/bd5e0cb6-0d43-4a96-bef0-bee01c7a88b1

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (K : Bool → Bool → Int) (g : Bool → Int) (n : Nat) :
    let T : Mat2 := ⟨K false false, K false true, K true false, K true true⟩
    let Tn := mat2Pow T n
    transferPow [false, true] K g n false = Tn.m00 * g false + Tn.m01 * g true ∧
    transferPow [false, true] K g n true  = Tn.m10 * g false + Tn.m11 * g true := by
  intro T
  induction n with
  | zero =>
    simp only [transferPow, mat2Pow, mat2Id]
    constructor <;> grind
  | succ n ih =>
    rcases ih with ⟨ih0, ih1⟩
    simp only [transferPow, transferStep, listSum, mat2Pow, mat2Mul, T]
    rw [ih0, ih1]
    constructor <;> grind
