-- Prove2me | solution 2 for ModPHammingCapacity.exact_p3_n32_n33_n49_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:59:11.081307+00:00
-- url     : https://prove2.me/submissions/b6b35a34-b841-45c9-b8ee-e9dab511e4eb

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_51.hex_37.Thm_ModPHammingCapacity_barLambdaMinP3_eq_val
import Theorems.hex_6d.hex_a2.Thm_ModPHammingCapacity_barLambdaP3_fast
import Theorems.hex_7a.hex_97.Thm_ModPHammingCapacity_bar_lambda_ge_of_sq_lt
import Theorems.hex_c0.hex_cc.Thm_ModPHammingCapacity_zwPow_one_plus_mod6

open ModPHammingCapacity

theorem solution :
    (barLambdaMinP3 32 < 0 ∧
      barDegP3 32 + (-barLambdaMinP3 32) > (rankP3 32 : Int) * (-barLambdaMinP3 32)) ∧
    (barLambdaMinP3 33 < 0 ∧
      barDegP3 33 + (-barLambdaMinP3 33) > (rankP3 33 : Int) * (-barLambdaMinP3 33)) ∧
    (barLambdaMinP3 49 < 0 ∧
      barDegP3 49 + (-barLambdaMinP3 49) > (rankP3 49 : Int) * (-barLambdaMinP3 49)) := by
  have h32_min : barLambdaMinP3 32 = -4782969 := by
    refine barLambdaMinP3_eq_val 32 (-4782969) 29 (by decide) (by decide) ?_ ?_
    · rw [barLambdaP3_fast]; decide
    · intro k hk1 hk32
      by_cases hk28 : k ≤ 28
      · refine bar_lambda_ge_of_sq_lt 32 k 4782969 (by decide) hk1 hk32 ?_
        have hp : (3 : Nat) ^ k ≤ 3 ^ 28 := Nat.pow_le_pow_right (by decide) hk28
        have hpi : ((3 ^ k : Nat) : Int) ≤ ((3 ^ 28 : Nat) : Int) := by exact_mod_cast hp
        have hnum : 4 * ((3 ^ 28 : Nat) : Int) ≤ 9 * (4782969 * 4782969) := by decide
        omega
      · have hcases : k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> (rw [barLambdaP3_fast]; decide)
  have h33_min : barLambdaMinP3 33 = -9565938 := by
    refine barLambdaMinP3_eq_val 33 (-9565938) 30 (by decide) (by decide) ?_ ?_
    · rw [barLambdaP3_fast]; decide
    · intro k hk1 hk33
      by_cases hk30 : k ≤ 30
      · refine bar_lambda_ge_of_sq_lt 33 k 9565938 (by decide) hk1 hk33 ?_
        have hp : (3 : Nat) ^ k ≤ 3 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
        have hpi : ((3 ^ k : Nat) : Int) ≤ ((3 ^ 30 : Nat) : Int) := by exact_mod_cast hp
        have hnum : 4 * ((3 ^ 30 : Nat) : Int) ≤ 9 * (9565938 * 9565938) := by decide
        omega
      · have hcases : k = 31 ∨ k = 32 ∨ k = 33 := by omega
        rcases hcases with rfl | rfl | rfl <;> (rw [barLambdaP3_fast]; decide)
  have h49_min : barLambdaMinP3 49 = -282429536481 := by
    refine barLambdaMinP3_eq_val 49 (-282429536481) 49 (by decide) (by decide) ?_ ?_
    · rw [barLambdaP3_fast]; decide
    · intro k hk1 hk49
      by_cases hk48 : k ≤ 48
      · refine bar_lambda_ge_of_sq_lt 49 k 282429536481 (by decide) hk1 hk49 ?_
        have hp : (3 : Nat) ^ k ≤ 3 ^ 48 := Nat.pow_le_pow_right (by decide) hk48
        have hpi : ((3 ^ k : Nat) : Int) ≤ ((3 ^ 48 : Nat) : Int) := by exact_mod_cast hp
        have hnum : 4 * ((3 ^ 48 : Nat) : Int) ≤ 9 * (282429536481 * 282429536481) := by decide
        omega
      · have hk49' : k = 49 := by omega
        subst hk49'; rw [barLambdaP3_fast]; decide
  have h32_deg : barDegP3 32 = 2863311531 := by
    simp only [barDegP3]; rw [zwPow_one_plus_mod6]; decide
  have h33_deg : barDegP3 33 = 5726623062 := by
    simp only [barDegP3]; rw [zwPow_one_plus_mod6]; decide
  have h49_deg : barDegP3 49 = 375299968947541 := by
    simp only [barDegP3]; rw [zwPow_one_plus_mod6]; decide
  rw [h32_min, h33_min, h49_min, h32_deg, h33_deg, h49_deg]
  decide
