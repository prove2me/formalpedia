-- Prove2me | solution 1 for ColomboGeneralK2.sort_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:43.95413+00:00
-- url     : https://prove2.me/submissions/b3d3d06f-5e83-4a35-ae2b-870ff441df92

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol



set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {I : Type*} [LinearOrder I] (S : Finset I) (t : I) :
    (S.erase t).sort = (S.sort).erase t := by
  apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort (S.erase t))
    ((Finset.sortedLT_sort S).pairwise.erase t).sortedLT
  intro x
  rw [Finset.mem_sort, (Finset.sort_nodup S (fun a b ↦ a ≤ b)).mem_erase_iff,
    Finset.mem_sort]
  simp
end ColomboGeneralK2
