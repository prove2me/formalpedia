-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairDetFinset_owner_laplace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:05.600556+00:00
-- url     : https://prove2.me/submissions/422d5aa4-c2f9-4322-ae72-1b587f5e1310

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_1b.hex_44.Thm_ColomboGeneralK2_eraseSortedPairVector
import Theorems.hex_56.hex_6d.Thm_ColomboGeneralK2_selectedPairDetFinset_eq
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_41.hex_91.Thm_ColomboGeneralK2_selectedPairDet_owner_laplace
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
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (S : Finset I) (hs : S.card = n + 1) :
    selectedPairDetFinset Z S =
      ∑ t ∈ S, ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
          selectedPairDetFinset (eraseFirstPartnerRows Z k) (S.erase t) := by
  rw [selectedPairDetFinset_eq Z S hs]
  rw [selectedPairDet_owner_laplace]
  let g : I → R := fun t ↦ ∑ k : Fin (2 * n + 1),
    (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
      selectedPairDetFinset (eraseFirstPartnerRows Z k) (S.erase t)
  let e := sortedPairEquiv S hs
  calc
    _ = ∑ h : Fin (n + 1), g (e h) := by
      apply Fintype.sum_congr
      intro h
      have ht : (sortedPairVectorOfCard S hs).get h ∈ S :=
        sortedPairVectorOfCard_get_mem S hs h
      have hcard : (S.erase ((sortedPairVectorOfCard S hs).get h)).card = n := by
        rw [Finset.card_erase_of_mem ht, hs]
        omega
      have herase := eraseSortedPairVector S hs h
      dsimp only [g, e]
      simp only [sortedPairEquiv_apply]
      apply Fintype.sum_congr
      intro k
      rw [selectedPairDetFinset_eq _ _ hcard]
      rw [← herase]
    _ = ∑ t : {x // x ∈ S}, g t :=
      (e.sum_comp (fun t : {x // x ∈ S} ↦ g t))
    _ = ∑ t ∈ S, g t := by
      rw [← Finset.sum_attach S g]
      rw [Finset.attach_eq_univ]
    _ = _ := by rfl
end ColomboGeneralK2
