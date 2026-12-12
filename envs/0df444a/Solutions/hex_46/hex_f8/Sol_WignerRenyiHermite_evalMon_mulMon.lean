-- Prove2me | solution 1 for WignerRenyiHermite.evalMon_mulMon
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:26:00.113217+00:00
-- url     : https://prove2.me/submissions/66a81cfe-bf0b-464d-9a57-84c6bddfedf9

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_f2.hex_14.Thm_WignerRenyiHermite_mul4_swap

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  simp only [evalMon, mulMon, Int.pow_add]
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1) * (env 2 ^ a2)) (env 3 ^ a3)
                  ((env 0 ^ b0) * (env 1 ^ b1) * (env 2 ^ b2)) (env 3 ^ b3)]
  congr 1
  rw [← mul4_swap ((env 0 ^ a0) * (env 1 ^ a1)) (env 2 ^ a2)
                  ((env 0 ^ b0) * (env 1 ^ b1)) (env 2 ^ b2)]
  congr 1
  rw [← mul4_swap (env 0 ^ a0) (env 1 ^ a1) (env 0 ^ b0) (env 1 ^ b1)]
