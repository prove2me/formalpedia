-- Prove2me | solution 1 for RleRelaxationV3.qLe_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:56:41.162092+00:00
-- url     : https://prove2.me/submissions/0ca0063a-536b-4d7a-a620-a95e31bcd76d

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos

open RleRelaxationV3

theorem solution {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  have hb := qDen_pos b
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (qDen_pos c))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (qDen_pos a))
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have ha1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have ha2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have ha3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
    omega
  exact Int.le_of_mul_le_mul_right hcomb hb
