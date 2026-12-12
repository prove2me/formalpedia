-- Prove2me | solution 1 for RleRelaxationV3.torus_region_v_le_neg_2_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:57:58.301535+00:00
-- url     : https://prove2.me/submissions/4dbd8baf-4497-4fe7-b8fd-92d9c6796e1d

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos

open RleRelaxationV3

theorem solution (v : Q) (hv : qLe v ⟨-2, 5, by decide⟩) :
    qLe ⟨2, 25, by decide⟩ (qMul (qOfInt (-2)) (s2dPoly v)) ∧
    (qEq ⟨2, 25, by decide⟩ (qMul (qOfInt (-2)) (s2dPoly v)) → qEq v ⟨-2, 5, by decide⟩) := by
  have hd := qDen_pos v
  have hv' : 5 * v.num ≤ -2 * (v.den : Int) := by dsimp only [qLe] at hv; omega
  have h1 : 0 ≤ -2 * (v.den : Int) - 5 * v.num := by omega
  have h2 : 0 < 7 * (v.den : Int) - 5 * v.num := by omega
  have hprod := int_mul_nn h1 (Int.le_of_lt h2)
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  have hid :
      -2 * ((v.den : Int) * (v.den : Int) + 2 * v.num * (v.den : Int) - 2 * (v.num * v.num)) * 25 -
      2 * (1 * (3 * ((v.den : Int) * (v.den : Int)))) =
      4 * ((-2 * (v.den : Int) - 5 * v.num) * (7 * (v.den : Int) - 5 * v.num)) := by grind
  constructor
  · dsimp only [qLe, s2dPoly, qOfInt, qMul]
    simp only [Int.natCast_mul, h1c, h3c]
    omega
  · intro heq
    dsimp only [qEq, s2dPoly, qOfInt, qMul] at heq ⊢
    simp only [Int.natCast_mul, h1c, h3c] at heq
    by_cases hgt1 : 0 < -2 * (v.den : Int) - 5 * v.num
    · have := int_mul_pos hgt1 h2; omega
    · omega
