-- Prove2me | solution 2 for IsingPottsLadderV4.potts_antiferro_mass_gap_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:47:07.90226+00:00
-- url     : https://prove2.me/submissions/c87781cd-ddd7-4200-ad8c-ad1d3cad9d97

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (q : Nat) (hq : 3 ≤ q) (a b : Int) (ha : 0 < a) (hab : a < b) :
    let lam0 := a + ((q : Int) - 1) * b
    let absLam1 := b - a
    0 < lam0 ∧
    0 < absLam1 ∧
    ((q : Int) - 1) * absLam1 < lam0 ∧
    2 * absLam1 < lam0 ∧
    (3 * a < b → a + b < 2 * (b - a)) := by
  intro lam0 absLam1
  have hq1 : (2 : Int) ≤ (q : Int) - 1 := by omega
  have h1 : 0 < ((q : Int) - 1) * b := Int.mul_pos (by omega) (by omega)
  have h2 : ((q : Int) - 1) * (b - a) < a + ((q : Int) - 1) * b := by
    have hqa : 0 < (q : Int) * a := Int.mul_pos (by omega) ha
    have hid : (a + ((q : Int) - 1) * b) - ((q : Int) - 1) * (b - a) = (q : Int) * a := by grind
    omega
  have h3 : 2 * (b - a) ≤ ((q : Int) - 1) * (b - a) :=
    Int.mul_le_mul_of_nonneg_right hq1 (by omega)
  exact ⟨by omega, by omega, h2, by omega, fun h3a => by omega⟩
