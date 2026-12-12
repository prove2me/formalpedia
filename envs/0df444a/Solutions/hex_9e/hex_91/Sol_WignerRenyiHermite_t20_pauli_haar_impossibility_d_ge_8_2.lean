-- Prove2me | solution 2 for WignerRenyiHermite.t20_pauli_haar_impossibility_d_ge_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:29:33.883024+00:00
-- url     : https://prove2.me/submissions/c523d64f-cee7-4140-8e5b-984bfe5cc8eb

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Mathlib.Tactic
open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (m : Nat) :
    let d : Int := (m : Int) + 8
    4 * (d + 1) ^ 4 < (d ^ 2 - 1) * (d - 3) ^ 4 := by
  intro d
  have hm : (0:Int) ≤ m := Int.natCast_nonneg m
  simp only [d]
  generalize (m:Int) = x at hm ⊢
  have h2 : 0 ≤ x^2 := sq_nonneg x
  have h3 : 0 ≤ x^3 := pow_nonneg hm 3
  have h4 : 0 ≤ x^4 := pow_nonneg hm 4
  have h5 : 0 ≤ x^5 := pow_nonneg hm 5
  have h6 : 0 ≤ x^6 := pow_nonneg hm 6
  nlinarith
