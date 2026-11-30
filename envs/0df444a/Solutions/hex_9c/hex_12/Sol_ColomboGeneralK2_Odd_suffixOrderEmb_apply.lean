-- Prove2me | solution 1 for ColomboGeneralK2.Odd.suffixOrderEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:40:07.022443+00:00
-- url     : https://prove2.me/submissions/7e7d7bb2-5bf4-4f31-954e-150b8afcee9e

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {a b n : Nat} (e : Fin (a + b) ↪o Fin n)
    (i : Fin b) : suffixOrderEmb e i = e (Fin.natAdd a i) := by
  rfl
end ColomboGeneralK2.Odd
