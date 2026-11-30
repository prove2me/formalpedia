-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairDetOfList_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:48.889052+00:00
-- url     : https://prove2.me/submissions/974e9a51-abc9-4d50-8366-4fd6d6094ea0

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (pairs : List I) (h : pairs.length = m) :
    selectedPairDetOfList Z pairs = selectedPairDet Z ⟨pairs, h⟩ := by
  simp [selectedPairDetOfList, h]
end ColomboGeneralK2
