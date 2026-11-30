-- Prove2me | solution 1 for ColomboGeneralK2.pairContraction_mem_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:32.378121+00:00
-- url     : https://prove2.me/submissions/3272348c-0c80-4828-a20c-3bab1f805f21

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_9f.hex_7c.Thm_ColomboGeneralK2_sideContraction_zero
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
omit [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (h : Fin n) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z (pairs.get h) 0 (Fin.succ k) *
        selectedPairDet (eraseFirstPartnerRows Z k) pairs) = 0 := by
  have hR := sideContraction_zero Z pairs h (1 : Fin 2)
  have hL := sideContraction_zero Z pairs h (0 : Fin 2)
  calc
    _ = Z (pairs.get h) 0 0 *
          (∑ k : Fin (2 * n + 1), (-1 : R) ^ (k : Nat) *
            Z (pairs.get h) (Fin.succ k) 1 *
              selectedPairDet (eraseFirstPartnerRows Z k) pairs) -
        Z (pairs.get h) 0 1 *
          (∑ k : Fin (2 * n + 1), (-1 : R) ^ (k : Nat) *
            Z (pairs.get h) (Fin.succ k) 0 *
              selectedPairDet (eraseFirstPartnerRows Z k) pairs) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [pairWedge]
        ring
    _ = 0 := by rw [hR, hL]; ring
end ColomboGeneralK2
