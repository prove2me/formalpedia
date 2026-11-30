-- Prove2me | solution 1 for ColomboGeneralK2.pairColumnEquiv_right_mate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:50.183001+00:00
-- url     : https://prove2.me/submissions/e3c7219a-f4cf-40cc-9231-7ee6d0541c1b

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_88.hex_ad.Thm_ColomboGeneralK2_pairCol_right_mate

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat} (h : Fin (n + 1)) :
    ((pairColumnEquiv (n + 1)) (h, 1)).succAbove (reducedPairCol h) =
      (pairColumnEquiv (n + 1)) (h, 0) :=
  pairCol_right_mate h
end ColomboGeneralK2
