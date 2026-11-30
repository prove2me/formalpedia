-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairMatrix_eq_wide_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:24.087822+00:00
-- url     : https://prove2.me/submissions/abb09596-ae81-4e0c-99a7-c8881505ab71

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    selectedPairMatrix Z pairs =
      (widePairMatrix Z).submatrix id (selectedPairColumn pairs) := by
  rfl
end ColomboGeneralK2
