-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairColumnEquiv_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:14.194503+00:00
-- url     : https://prove2.me/submissions/c4f4a2b4-37b0-453c-aac6-e3cd9760f6b2

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat} (S : Finset I)
    (hs : S.card = m) : Function.Injective (selectedPairColumnEquiv S hs) :=
  (selectedPairColumnEquiv S hs).injective
end ColomboGeneralK2
