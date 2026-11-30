-- Prove2me | solution 1 for ColomboGeneralK2.recursivePf_pullbackFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:40.258344+00:00
-- url     : https://prove2.me/submissions/1e7b6260-1d7b-40e0-a295-4e66312affcc

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_e1.hex_e8.Thm_ColomboGeneralK2_finsetADMSRhs_row_recurrence
import Theorems.hex_84.hex_c6.Thm_ColomboGeneralK2_pullbackFinset_eraseFirstPartnerRows
import Theorems.hex_a4.hex_45.Thm_ColomboGeneralK2_finsetADMSRhs_zero
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol


attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution (m : Nat)
    (Z : I → Fin (2 * m) → Fin 2 → R) (w : I → R) (U : Finset I) :
    recursivePf m (pullbackFinset Z w U) = finsetADMSRhs m Z w U := by
  induction m with
  | zero =>
      rw [finsetADMSRhs_zero]
      rfl
  | succ n ih =>
      rw [finsetADMSRhs_row_recurrence]
      simp only [recursivePf]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← pullbackFinset_eraseFirstPartnerRows]
      rw [ih]
end ColomboGeneralK2
