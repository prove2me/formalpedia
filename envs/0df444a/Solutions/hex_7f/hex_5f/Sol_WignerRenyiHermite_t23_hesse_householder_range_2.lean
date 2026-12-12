-- Prove2me | solution 2 for WignerRenyiHermite.t23_hesse_householder_range
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:29:59.721449+00:00
-- url     : https://prove2.me/submissions/6d05548e-7810-48e8-ae40-e74e10103801

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close
import Theorems.hex_50.hex_0b.Thm_WignerRenyiHermite_sq_nonneg

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    144 ≤ 16 * (2 * c + 1) ^ 2 + 144 ∧
    16 * (2 * c + 1) ^ 2 + 144 ≤ 288 := by
  have hsq_eq : (2 * c + 1) ^ 2 = (2 * c + 1) * (2 * c + 1) := by
    apply poly_close c 0 0 0 (.pow (.add (.mul (.const 2) (.var 0)) (.const 1)) 2)
      (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.add (.mul (.const 2) (.var 0)) (.const 1))) <;> rfl
  rw [hsq_eq]
  have hsq : 0 ≤ (2 * c + 1) * (2 * c + 1) := sq_nonneg (2 * c + 1)
  have h1a : -2 ≤ 2 * c := Int.mul_le_mul_of_nonneg_left hlo (by decide : (0 : Int) ≤ 2)
  have h1b : 2 * c ≤ 2 := Int.mul_le_mul_of_nonneg_left hhi (by decide : (0 : Int) ≤ 2)
  have hbd : (2 * c + 1) * (2 * c + 1) ≤ 9 := by
    have h1 : 0 ≤ (3 - (2 * c + 1)) * (3 + (2 * c + 1)) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (3 - (2 * c + 1)) * (3 + (2 * c + 1)) = 9 - (2 * c + 1) * (2 * c + 1) := by
      apply poly_close c 0 0 0
        (.mul (.sub (.const 3) (.add (.mul (.const 2) (.var 0)) (.const 1)))
              (.add (.const 3) (.add (.mul (.const 2) (.var 0)) (.const 1))))
        (.sub (.const 9) (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.add (.mul (.const 2) (.var 0)) (.const 1)))) <;> rfl
    rw [h2] at h1
    exact Int.sub_nonneg.mp h1
  have hmul_lo : 0 ≤ 16 * ((2 * c + 1) * (2 * c + 1)) := Int.mul_nonneg (by decide) hsq
  have hmul_hi : 16 * ((2 * c + 1) * (2 * c + 1)) ≤ 144 := Int.mul_le_mul_of_nonneg_left hbd (by decide : (0 : Int) ≤ 16)
  exact ⟨Int.add_le_add_right hmul_lo 144, Int.add_le_add_right hmul_hi 144⟩
