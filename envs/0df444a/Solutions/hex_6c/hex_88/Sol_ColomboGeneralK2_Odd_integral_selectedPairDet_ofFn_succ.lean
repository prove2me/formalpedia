-- Prove2me | solution 1 for ColomboGeneralK2.Odd.integral_selectedPairDet_ofFn_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:12.881456+00:00
-- url     : https://prove2.me/submissions/f0bf9a01-3231-4cab-bb09-e3703826e4bf

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
import Theorems.hex_d2.hex_6f.Thm_ColomboGeneralK2_Odd_pairWedge_integrable
import Theorems.hex_dd.hex_ca.Thm_ColomboGeneralK2_Odd_pairIntegrable_eraseFirstPartnerRows
import Theorems.hex_b3.hex_13.Thm_ColomboGeneralK2_Odd_integral_mul_coord_erase
import Theorems.hex_42.hex_fd.Thm_ColomboGeneralK2_Odd_integrable_mul_coord_erase
import Theorems.hex_b6.hex_60.Thm_ColomboGeneralK2_Odd_selectedPairDet_ofFn_owner_laplace
import Theorems.hex_b1.hex_0d.Thm_ColomboGeneralK2_Odd_selectedPairDet_ofFn_integrable
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat}
    [SigmaFinite mu]
    (Z : X → Fin (2 * (n + 1)) → Fin 2 → Real)
    (hZ : PairIntegrable mu Z) :
    (∫ t : Fin (n + 1) → X,
        selectedPairDet Z (List.Vector.ofFn t)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu)) =
      ∑ _h : Fin (n + 1), ∑ k : Fin (2 * n + 1),
        (-1 : Real) ^ (k : Nat) *
          (∫ x, pairWedge Z x 0 (Fin.succ k) ∂mu) *
          ∫ y : Fin n → X,
            selectedPairDet (eraseFirstPartnerRows Z k) (List.Vector.ofFn y)
            ∂(Measure.pi fun _ : Fin n ↦ mu) := by
  have hterm : ∀ (h : Fin (n + 1)) (k : Fin (2 * n + 1)),
      Integrable
        (fun t : Fin (n + 1) → X ↦
          (-1 : Real) ^ (k : Nat) * pairWedge Z (t h) 0 (Fin.succ k) *
            selectedPairDet (eraseFirstPartnerRows Z k)
              (List.Vector.ofFn fun q ↦ t (h.succAbove q)))
        (Measure.pi fun _ : Fin (n + 1) ↦ mu) := by
    intro h k
    have hw : Integrable (fun x ↦ pairWedge Z x 0 (Fin.succ k)) mu :=
      pairWedge_integrable mu hZ 0 (Fin.succ k)
    have hd : Integrable
        (fun y : Fin n → X ↦ selectedPairDet (eraseFirstPartnerRows Z k)
          (List.Vector.ofFn y))
        (Measure.pi fun _ : Fin n ↦ mu) :=
      selectedPairDet_ofFn_integrable mu (eraseFirstPartnerRows Z k)
        (pairIntegrable_eraseFirstPartnerRows mu hZ k)
    have hp := integrable_mul_coord_erase mu h hw hd
    simpa only [mul_assoc] using hp.const_mul ((-1 : Real) ^ (k : Nat))
  calc
    _ = ∫ t : Fin (n + 1) → X,
        ∑ h : Fin (n + 1), ∑ k : Fin (2 * n + 1),
          (-1 : Real) ^ (k : Nat) * pairWedge Z (t h) 0 (Fin.succ k) *
            selectedPairDet (eraseFirstPartnerRows Z k)
              (List.Vector.ofFn fun q ↦ t (h.succAbove q))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu) := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact selectedPairDet_ofFn_owner_laplace Z t
    _ = ∑ h : Fin (n + 1), ∑ k : Fin (2 * n + 1),
        ∫ t : Fin (n + 1) → X,
          (-1 : Real) ^ (k : Nat) * pairWedge Z (t h) 0 (Fin.succ k) *
            selectedPairDet (eraseFirstPartnerRows Z k)
              (List.Vector.ofFn fun q ↦ t (h.succAbove q))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu) := by
      rw [integral_finsetSum Finset.univ]
      · apply Fintype.sum_congr
        intro h
        rw [integral_finsetSum Finset.univ]
        intro k hk
        exact hterm h k
      · intro h hh
        exact integrable_finsetSum Finset.univ (fun k hk ↦ hterm h k)
    _ = _ := by
      apply Fintype.sum_congr
      intro h
      apply Fintype.sum_congr
      intro k
      calc
        (∫ t : Fin (n + 1) → X,
            (-1 : Real) ^ (k : Nat) * pairWedge Z (t h) 0 (Fin.succ k) *
              selectedPairDet (eraseFirstPartnerRows Z k)
                (List.Vector.ofFn fun q ↦ t (h.succAbove q))
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu)) =
            (-1 : Real) ^ (k : Nat) *
              ∫ t : Fin (n + 1) → X,
                pairWedge Z (t h) 0 (Fin.succ k) *
                  selectedPairDet (eraseFirstPartnerRows Z k)
                    (List.Vector.ofFn fun q ↦ t (h.succAbove q))
                ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu) := by
          simpa only [mul_assoc] using integral_const_mul
            ((-1 : Real) ^ (k : Nat))
            (fun t : Fin (n + 1) → X ↦
              pairWedge Z (t h) 0 (Fin.succ k) *
                selectedPairDet (eraseFirstPartnerRows Z k)
                  (List.Vector.ofFn fun q ↦ t (h.succAbove q)))
        _ = _ := by
          rw [integral_mul_coord_erase mu h
            (fun x ↦ pairWedge Z x 0 (Fin.succ k))
            (fun y ↦ selectedPairDet (eraseFirstPartnerRows Z k)
              (List.Vector.ofFn y))]
          ring
end ColomboGeneralK2.Odd
