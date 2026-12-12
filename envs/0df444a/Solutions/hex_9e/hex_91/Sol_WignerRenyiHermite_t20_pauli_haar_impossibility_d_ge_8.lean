-- Prove2me | solution 1 for WignerRenyiHermite.t20_pauli_haar_impossibility_d_ge_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:29:09.782539+00:00
-- url     : https://prove2.me/submissions/1262e202-4ae8-4760-b36b-4f0ed471efa3

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_af.hex_9c.Thm_WignerRenyiHermite_int_pow_nonneg
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (m : Nat) :
    let d : Int := (m : Int) + 8
    4 * (d + 1) ^ 4 < (d ^ 2 - 1) * (d - 3) ^ 4 := by
  intro d
  have hid :
      (d ^ 2 - 1) * (d - 3) ^ 4 - 4 * (d + 1) ^ 4
      = (d - 8) ^ 6 + 36 * (d - 8) ^ 5 + 529 * (d - 8) ^ 4
      + 4016 * (d - 8) ^ 3 + 16131 * (d - 8) ^ 2 + 29836 * (d - 8) + 13131 := by
    have hd : d = (d - 8) + 8 := by omega
    conv => lhs; rw [hd]
    apply poly_close (d - 8) 0 0 0
      (.sub
        (.mul (.sub (.pow (.add (.var 0) (.const 8)) 2) (.const 1)) (.pow (.sub (.add (.var 0) (.const 8)) (.const 3)) 4))
        (.mul (.const 4) (.pow (.add (.add (.var 0) (.const 8)) (.const 1)) 4)))
      (.add (.add (.add (.add (.add (.add
        (.pow (.var 0) 6)
        (.mul (.const 36) (.pow (.var 0) 5)))
        (.mul (.const 529) (.pow (.var 0) 4)))
        (.mul (.const 4016) (.pow (.var 0) 3)))
        (.mul (.const 16131) (.pow (.var 0) 2)))
        (.mul (.const 29836) (.var 0)))
        (.const 13131)) <;> rfl
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have ht : 0 ≤ d - 8 := by dsimp only [d]; omega
  have h1 := int_pow_nonneg (d - 8) ht 1
  have h2 := int_pow_nonneg (d - 8) ht 2
  have h3 := int_pow_nonneg (d - 8) ht 3
  have h4 := int_pow_nonneg (d - 8) ht 4
  have h5 := int_pow_nonneg (d - 8) ht 5
  have h6 := int_pow_nonneg (d - 8) ht 6
  omega
