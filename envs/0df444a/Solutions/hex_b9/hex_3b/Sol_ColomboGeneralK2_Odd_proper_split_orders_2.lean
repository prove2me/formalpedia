-- Prove2me | solution 2 for ColomboGeneralK2.Odd.proper_split_orders
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:15:13.672459+00:00
-- url     : https://prove2.me/submissions/3437a7e0-b241-47bc-9e40-0f05e959f85a

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
theorem solution (a b : Nat) :
    a + 1 < (a + 1) + (b + 1) ∧ b + 1 < (a + 1) + (b + 1) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
