-- Prove2me | solution 1 for RleRelaxationV3.slice_neg_k_dominates_neg_2s
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:59:59.364774+00:00
-- url     : https://prove2.me/submissions/55961634-8e6e-4bf9-bc70-996536564c13

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos

open RleRelaxationV3

theorem solution (u : Q)
    (hu0 : qLt ⟨1, 4, by decide⟩ u) (hu1 : qLt u ⟨7, 10, by decide⟩) :
    qLt (qMul (qOfInt (-2)) (s0Poly u)) (qNeg (k1dPoly u)) := by
  have hd := qDen_pos u
  have h1 : 0 < 4 * u.num - (u.den : Int) := by dsimp only [qLt] at hu0; omega
  have h2 : 0 < 7 * (u.den : Int) - 10 * u.num := by dsimp only [qLt] at hu1; omega
  have hprod := int_mul_pos h1 h2
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  dsimp only [qLt, qNeg, k1dPoly, s0Poly, qOfInt, qMul]
  simp only [Int.natCast_mul, h1c, h3c]
  have hid :
      -(8 * (u.num * u.num) - 10 * u.num * (u.den : Int) + 3 * ((u.den : Int) * (u.den : Int))) *
        (1 * (3 * ((u.den : Int) * (u.den : Int)))) -
      -2 * ((u.den : Int) * (u.den : Int) + 4 * u.num * (u.den : Int) - 8 * (u.num * u.num)) *
        ((u.den : Int) * (u.den : Int)) =
      ((u.den : Int) * (u.den : Int)) * ((4 * u.num - (u.den : Int)) * (7 * (u.den : Int) - 10 * u.num)) := by grind
  have hpos := int_mul_pos (int_mul_pos hd hd) hprod
  omega
