-- Prove2me | solution 1 for IsingPottsLadderV4.os_multitime_factorization_and_positivity
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:44:17.468017+00:00
-- url     : https://prove2.me/submissions/bf24e4cd-0ab8-45ad-b5b6-de3ad9988af6

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (Wplus F G : Bool → Nat → Int) (M : Nat) :
    osPairing Wplus F G M =
      osBoundaryProj Wplus F M false * osBoundaryProj Wplus G M false +
      osBoundaryProj Wplus F M true * osBoundaryProj Wplus G M true ∧
    0 ≤ osPairing Wplus F F M := by
  have scale (c : Int) (h : Nat → Int) (k : Nat) :
      sumFin (fun j => c * h j) k = c * sumFin h k := by
    induction k with
    | zero => exact (Int.mul_zero c).symm
    | succ k ih => rw [sumFin, sumFin, ih, Int.mul_add]
  have factor (f g : Nat → Int) (m : Nat) :
      sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by
    have rows : (fun i => sumFin (fun j => f i * g j) m) = (fun i => sumFin g m * f i) := by
      funext i
      exact (scale (f i) g m).trans (Int.mul_comm _ _)
    rw [rows, scale, Int.mul_comm]
  have square (a : Int) : 0 ≤ a * a := by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold osPairing osBoundaryProj
  constructor
  · rw [factor, factor]
  · rw [factor, factor]
    exact Int.add_nonneg (square _) (square _)
