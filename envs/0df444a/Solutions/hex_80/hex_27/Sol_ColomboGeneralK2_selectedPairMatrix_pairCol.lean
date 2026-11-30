-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairMatrix_pairCol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:17:26.511948+00:00
-- url     : https://prove2.me/submissions/02a3d374-1625-4c6b-adba-540fb7ed469f

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m)
    (row : Fin (2 * m)) (q : Fin m) (side : Fin 2) :
    selectedPairMatrix Z pairs row (pairCol m q side) = Z (pairs.get q) row side := by
  simp [selectedPairMatrix, pairCol]
end ColomboGeneralK2
