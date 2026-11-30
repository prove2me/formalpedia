-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairDet_eq_wide_submatrix_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:02.756638+00:00
-- url     : https://prove2.me/submissions/ad15f3e3-88c8-4f41-b15d-1ba6d5dc46fa

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_6d.hex_88.Thm_ColomboGeneralK2_selectedPairMatrix_eq_wide_submatrix

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    selectedPairDet Z pairs =
      ((widePairMatrix Z).submatrix id (selectedPairColumn pairs)).det := by
  rw [selectedPairDet, selectedPairMatrix_eq_wide_submatrix]
end ColomboGeneralK2
