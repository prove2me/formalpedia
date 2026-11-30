-- Prove2me | solution 1 for ColomboGeneralK2.Odd.proper_split_orders
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:14.435205+00:00
-- url     : https://prove2.me/submissions/dc812b12-f24f-43d5-8057-04d9e89d6d34

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution (a b : Nat) :
    a + 1 < (a + 1) + (b + 1) ∧ b + 1 < (a + 1) + (b + 1) := by
  omega
end ColomboGeneralK2.Odd
