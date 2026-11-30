-- Prove2me | solution 1 for ColomboGeneralK2.Odd.marsden_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:50.202694+00:00
-- url     : https://prove2.me/submissions/9123541f-bea2-4e49-a6d5-451a83045a1f

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_b9.hex_1a.Thm_ColomboGeneralK2_Odd_knotAt_mono
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_43.hex_71.Thm_ColomboGeneralK2_Odd_splineOn_support
import Theorems.hex_59.hex_7b.Thm_ColomboGeneralK2_Odd_splineOn_eq_zero_of_flat
import Theorems.hex_72.hex_be.Thm_ColomboGeneralK2_Odd_marsdenPsi_succ
import Theorems.hex_0e.hex_f0.Thm_P2M_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator__e160f3d8e983
import Theorems.hex_79.hex_51.Thm_ColomboGeneralK2_Odd_sum_finCast
import Theorems.hex_49.hex_f0.Thm_ColomboGeneralK2_Odd_marsden_interior_coeff
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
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
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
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
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (d : Nat) (hd : d + 1 ≤ n) (t y : ℝ)
    (hy : knotAt K d ≤ y ∧ y < knotAt K (n - d - 1)) :
    (t - y) ^ d = ∑ i : Fin (n - d - 1), marsdenPsi K d (i : Nat) t * splineOn K (i : Nat) d y := by
  induction d with
  | zero =>
      have hsum : (∑ i : Fin (n - 1), splineOn K (i : Nat) 0 y) = 1 := by
        rw [splineOn_zero_sum_eq_indicator' hK]
        have hcond : knotAt K 0 ≤ y ∧ y < knotAt K (n - 1) := by
          exact ⟨hy.1, by simpa using hy.2⟩
        simp [hcond]
      simpa only [marsdenPsi, Fin.prod_univ_zero, pow_zero, one_mul, Nat.sub_zero] using hsum.symm
  | succ d ih =>
      rw [pow_succ]
      have hih : (t - y) ^ d =
          ∑ i : Fin (n - d - 1), marsdenPsi K d (i : Nat) t * splineOn K (i : Nat) d y := by
        apply ih
        · omega
        · constructor
          · exact le_trans ((knotAt_mono hK) (show d ≤ d + 1 by omega)) hy.1
          · exact lt_of_lt_of_le hy.2
              ((knotAt_mono hK) (show n - d - 2 ≤ n - d - 1 by omega))
      rw [hih]
      rw [sum_finCast (by omega : n - d - 1 = (n - d - 2) + 1)
        (fun i : Fin (n - d - 1) ↦ marsdenPsi K d (i : Nat) t * splineOn K (i : Nat) d y)]
      rw [sum_finCast (by omega : n - (d + 1) - 1 = n - d - 2)
        (fun i : Fin (n - (d + 1) - 1) ↦ marsdenPsi K (d + 1) (i : Nat) t * splineOn K (i : Nat) (d + 1) y)]
      have hexpand : (∑ i : Fin (n - d - 2),
          marsdenPsi K (d + 1) (i : Nat) t * splineOn K (i : Nat) (d + 1) y) =
          (∑ i : Fin (n - d - 2),
            (t - knotAt K ((i : Nat) + d + 1)) * marsdenPsi K d (i : Nat) t * wLK K (i : Nat) d y *
              splineOn K (i : Nat) d y) +
          (∑ i : Fin (n - d - 2),
            (t - knotAt K ((i : Nat) + d + 1)) * marsdenPsi K d (i : Nat) t * wRK K (i : Nat) d y *
              splineOn K ((i : Nat) + 1) d y) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [splineOn_succ]
        rw [marsdenPsi_succ]
        ring
      rw [hexpand]
      have hfirst : (∑ i : Fin (n - d - 2),
          (t - knotAt K ((i : Nat) + d + 1)) * marsdenPsi K d (i : Nat) t * wLK K (i : Nat) d y *
            splineOn K (i : Nat) d y) =
        ∑ j : Fin ((n - d - 2) + 1),
          (if hj : (j : Nat) < n - d - 2 then
            (t - knotAt K ((j : Nat) + d + 1)) * marsdenPsi K d (j : Nat) t * wLK K (j : Nat) d y
          else 0) * splineOn K (j : Nat) d y := by
        symm
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ i : Fin (n - d - 2),
            (if hj : ((i.castSucc : Fin ((n - d - 2) + 1)) : Nat) < n - d - 2 then
              (t - knotAt K (((i.castSucc : Fin ((n - d - 2) + 1)) : Nat) + d + 1)) *
                marsdenPsi K d ((i.castSucc : Fin ((n - d - 2) + 1)) : Nat) t *
                wLK K ((i.castSucc : Fin ((n - d - 2) + 1)) : Nat) d y
            else 0) * splineOn K ((i.castSucc : Fin ((n - d - 2) + 1)) : Nat) d y) =
          ∑ i : Fin (n - d - 2),
            (t - knotAt K ((i : Nat) + d + 1)) * marsdenPsi K d (i : Nat) t * wLK K (i : Nat) d y *
              splineOn K (i : Nat) d y := by
          apply Finset.sum_congr rfl
          intro i _
          simp
        have h2 : (if hj : ((Fin.last (n - d - 2) : Fin ((n - d - 2) + 1)) : Nat) < n - d - 2 then
            (t - knotAt K (((Fin.last (n - d - 2) : Fin ((n - d - 2) + 1)) : Nat) + d + 1)) *
              marsdenPsi K d ((Fin.last (n - d - 2) : Fin ((n - d - 2) + 1)) : Nat) t *
              wLK K ((Fin.last (n - d - 2) : Fin ((n - d - 2) + 1)) : Nat) d y
          else 0) * splineOn K ((Fin.last (n - d - 2) : Fin ((n - d - 2) + 1)) : Nat) d y = 0 := by
          simp
        rw [h1, h2, add_zero]
      have hsecond : (∑ i : Fin (n - d - 2),
          (t - knotAt K ((i : Nat) + d + 1)) * marsdenPsi K d (i : Nat) t * wRK K (i : Nat) d y *
            splineOn K ((i : Nat) + 1) d y) =
        ∑ j : Fin ((n - d - 2) + 1),
          (if hj : 0 < (j : Nat) then
            (t - knotAt K ((j : Nat) + d)) * marsdenPsi K d ((j : Nat) - 1) t * wRK K ((j : Nat) - 1) d y
          else 0) * splineOn K (j : Nat) d y := by
        symm
        rw [Fin.sum_univ_succ]
        have h1 : (if hj : 0 < ((0 : Fin ((n - d - 2) + 1)) : Nat) then
            (t - knotAt K (((0 : Fin ((n - d - 2) + 1)) : Nat) + d)) *
              marsdenPsi K d (((0 : Fin ((n - d - 2) + 1)) : Nat) - 1) t *
              wRK K (((0 : Fin ((n - d - 2) + 1)) : Nat) - 1) d y
          else 0) * splineOn K ((0 : Fin ((n - d - 2) + 1)) : Nat) d y = 0 := by
          simp
        have h2 : (∑ i : Fin (n - d - 2),
            (if hj : 0 < ((i.succ : Fin ((n - d - 2) + 1)) : Nat) then
              (t - knotAt K (((i.succ : Fin ((n - d - 2) + 1)) : Nat) + d)) *
                marsdenPsi K d (((i.succ : Fin ((n - d - 2) + 1)) : Nat) - 1) t *
                wRK K (((i.succ : Fin ((n - d - 2) + 1)) : Nat) - 1) d y
            else 0) * splineOn K ((i.succ : Fin ((n - d - 2) + 1)) : Nat) d y) =
          ∑ i : Fin (n - d - 2),
            (t - knotAt K ((i : Nat) + d + 1)) * marsdenPsi K d (i : Nat) t * wRK K (i : Nat) d y *
              splineOn K ((i : Nat) + 1) d y := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [Fin.val_succ]
          have h1 : (i : Nat) + 1 + d = (i : Nat) + d + 1 := by omega
          have h2' : (i : Nat) + 1 - 1 = (i : Nat) := by omega
          rw [h1, h2']
          simp
        rw [h1, h2, zero_add]
      rw [hfirst, hsecond]
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj0 : (j : Nat) = 0
      · have hN : splineOn K 0 d y = 0 := by
          by_contra hne
          have hs := splineOn_support hK 0 d y hne
          exact not_lt_of_ge hy.1 (by simpa using hs.2)
        have hj' : j = 0 := Fin.eq_of_val_eq hj0
        rw [hj']
        simp [hN]
      · by_cases hjlast : (j : Nat) = n - d - 2
        · have hN : splineOn K (n - d - 2) d y = 0 := by
            by_contra hne
            have hs := splineOn_support hK (n - d - 2) d y hne
            exact not_lt_of_ge hs.1 hy.2
          have hj' : j = ⟨n - d - 2, by
            have : (n - d - 2) < (n - d - 2) + 1 := by omega
            exact this⟩ := Fin.eq_of_val_eq hjlast
          rw [hj']
          simp [hN]
        · have hjpos : 0 < (j : Nat) := Nat.pos_of_ne_zero hj0
          have hjtop : (j : Nat) < n - d - 2 := by
            have hle : (j : Nat) ≤ n - d - 2 := by omega
            exact lt_of_le_of_ne hle hjlast
          by_cases hflat : knotAt K ((j : Nat) + d + 1) = knotAt K (j : Nat)
          · have hN : splineOn K (j : Nat) d y = 0 :=
              splineOn_eq_zero_of_flat hK (j : Nat) d y hflat.symm
            simp [hjpos, hjtop, hN]
          · have hc := marsden_interior_coeff hK d (j : Nat) t y hjpos hflat
            simp [hjpos, hjtop]
            rw [← add_mul]
            rw [hc]
            ring
end ColomboGeneralK2.Odd
