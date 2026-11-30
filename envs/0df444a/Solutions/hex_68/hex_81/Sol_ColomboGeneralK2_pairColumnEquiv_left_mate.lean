-- Prove2me | solution 1 for ColomboGeneralK2.pairColumnEquiv_left_mate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:00.200565+00:00
-- url     : https://prove2.me/submissions/6f79cc54-fbba-4c6a-b800-30e6f0ae8605

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_d5.hex_62.Thm_ColomboGeneralK2_pairCol_left_mate

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat} (h : Fin (n + 1)) :
    ((pairColumnEquiv (n + 1)) (h, 0)).succAbove (reducedPairCol h) =
      (pairColumnEquiv (n + 1)) (h, 1) :=
  pairCol_left_mate h
end ColomboGeneralK2
