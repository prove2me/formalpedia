-- Prove2me | solution 1 for ColomboGeneralK2.canonicalRows_even_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:06.269352+00:00
-- url     : https://prove2.me/submissions/f79a3161-7b41-48f9-afee-e6515fb018de

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Theorems.hex_5e.hex_bc.Thm_ColomboGeneralK2_canonicalRows_succ

set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution (n : Nat) :
    (List.ofFn id : List (Fin (2 * (n + 1)))) =
      (0 : Fin (2 * (n + 1))) ::
        List.ofFn (fun row : Fin (2 * n + 1) ↦ Fin.succ row) := by
  change canonicalRows ((2 * n + 1) + 1) = _
  exact canonicalRows_succ (2 * n + 1)
end ColomboGeneralK2
