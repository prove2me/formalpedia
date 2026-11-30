-- Prove2me | solution 1 for ColomboGeneralK2.weighted_contraction_powerset_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:10.043115+00:00
-- url     : https://prove2.me/submissions/877466dd-6642-4d4f-99e5-974f17daf73c

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_27.hex_fa.Thm_ColomboGeneralK2_pairContraction_finset_mem_zero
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
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R) (w : I → R)
    (U : Finset I) {t : I} (_htU : t ∈ U) :
    (∑ S ∈ (U.erase t).powersetCard n,
      (∏ r ∈ S, w r) *
        (∑ k : Fin (2 * n + 1),
          (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
            selectedPairDetFinset (eraseFirstPartnerRows Z k) S)) =
    ∑ S ∈ U.powersetCard n,
      (∏ r ∈ S, w r) *
        (∑ k : Fin (2 * n + 1),
          (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
            selectedPairDetFinset (eraseFirstPartnerRows Z k) S) := by
  apply Finset.sum_subset
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨fun x hx ↦ (Finset.mem_erase.mp (hS.1 hx)).2, hS.2⟩
  · intro S hSU hSnot
    rw [Finset.mem_powersetCard] at hSU
    have htS : t ∈ S := by
      by_contra htS
      apply hSnot
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hSU.2⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨by
        intro hxt
        subst x
        exact htS hx, hSU.1 hx⟩
    rw [pairContraction_finset_mem_zero Z S hSU.2 htS]
    simp
end ColomboGeneralK2
