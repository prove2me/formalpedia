-- Prove2me | solution 1 for ColomboGeneralK2.pullbackFinset_eraseFirstPartnerRows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:22.496568+00:00
-- url     : https://prove2.me/submissions/2bb8588f-16f8-4413-bc30-624a25a67480

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
omit [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (w : I → R) (U : Finset I) (k : Fin (2 * n + 1)) :
    pullbackFinset (eraseFirstPartnerRows Z k) w U =
      (pullbackFinset Z w U).submatrix
        (fun i ↦ Fin.succ (k.succAbove i))
        (fun j ↦ Fin.succ (k.succAbove j)) := by
  rfl
end ColomboGeneralK2
