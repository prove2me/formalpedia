-- Prove2me | solution 1 for RleRelaxationV3.torus_region_u_le_16_25
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:57:41.816561+00:00
-- url     : https://prove2.me/submissions/cf39431f-f850-430f-9bd7-8a4f53c8e1c8

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos

open RleRelaxationV3

theorem solution (u : Q) (hu0 : qLe qZero u) (hu1 : qLe u ⟨16, 25, by decide⟩) :
    qLt ⟨2, 25, by decide⟩ (s0Poly u) := by
  have hd := qDen_pos u
  have h0 : 0 ≤ u.num := by dsimp only [qLe, qZero] at hu0; omega
  have h1 : 25 * u.num ≤ 16 * (u.den : Int) := by dsimp only [qLe] at hu1; omega
  have hp1 : 0 ≤ (16 * (u.den : Int) - 25 * u.num) * (200 * u.num + 28 * (u.den : Int)) :=
    int_mul_nn (by omega) (by omega)
  have hp2 : 0 < 27 * ((u.den : Int) * (u.den : Int)) := int_mul_pos (by omega) (int_mul_pos hd hd)
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  dsimp only [qLt, s0Poly]
  simp only [Int.natCast_mul, h3c]
  have hid :
      25 * (((u.den : Int) * (u.den : Int) + 4 * u.num * (u.den : Int) - 8 * (u.num * u.num)) * 25 -
            2 * (3 * ((u.den : Int) * (u.den : Int)))) =
      (16 * (u.den : Int) - 25 * u.num) * (200 * u.num + 28 * (u.den : Int)) +
      27 * ((u.den : Int) * (u.den : Int)) := by grind
  omega
