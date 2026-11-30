-- Prove2me | solution 1 for ColomboGeneralK2.naturalFinsetShuffle_eq_transition_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:37.334143+00:00
-- url     : https://prove2.me/submissions/408576c5-651a-49cf-99cb-69abf9b04a25

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_f2.hex_86.Thm_ColomboGeneralK2_referenceAdjacentEquiv_eq_naturalPowerEquiv
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2) :
    naturalFinsetShuffle S hs hc =
      (naturalPairTransition S hs hc).trans (fixedAntiPowerShuffle m) := by
  ext x
  apply (naturalPowerEquiv m).injective
  simp only [naturalFinsetShuffle, selectedAntiListing, naturalPairTransition,
    fixedAntiPowerShuffle, Equiv.trans_apply, Equiv.permCongr_apply,
    Equiv.apply_symm_apply]
  rw [← referenceAdjacentEquiv_eq_naturalPowerEquiv m]
  simp only [referenceAdjacentEquiv, finsetPairedShuffle]
  simpa only [antiDiagonalPairEquiv, pairedColumnEquiv, Equiv.trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply] using (congrArg
    (fun z ↦ antiPowerPerm (m + 2) (pairColumnEquiv (m + 2) z))
    (pairedTransition_reference_apply
      (selectedComplementPairEquiv S hs hc) (referencePairEquiv m)
      (naturalPairDecode m x))).symm
end ColomboGeneralK2
