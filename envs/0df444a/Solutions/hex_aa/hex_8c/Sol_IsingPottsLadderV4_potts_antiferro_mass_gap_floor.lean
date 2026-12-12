-- Prove2me | solution 1 for IsingPottsLadderV4.potts_antiferro_mass_gap_floor
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:46:57.831741+00:00
-- url     : https://prove2.me/submissions/7227ca1f-ccdb-4b9f-a3af-990d51238f83

import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic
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
  dsimp only
  have hq' : 2 ≤ (q : Int) - 1 := by omega
  have hd : 0 < b - a := by omega
  have hp : 0 < (q : Int) * a :=
    mul_pos (by omega) ha
  have hgap : ((q : Int) - 1) * (b - a) < a + ((q : Int) - 1) * b := by
    linarith
  have htwo := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq' hd.le) hgap
  exact ⟨by omega, hd, hgap, htwo, by omega⟩
