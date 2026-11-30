-- Prove2me | solution 1 for ColomboGeneralK2.Odd.sampleInsertions_count_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:47.620877+00:00
-- url     : https://prove2.me/submissions/a4b3bfd3-5fc7-4512-9295-653a060f12c4

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_4f.hex_0a.Thm_ColomboGeneralK2_Odd_List_filter_replicate
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_9e.hex_f5.Thm_ColomboGeneralK2_Odd_card_fin_below
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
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
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (x : Fin (2 * m) → ℝ) (hx : StrictMono x)
    (r : Fin (2 * m)) :
    ((sampleInsertions x).filter (fun σ => σ < x r)).length = (r : Nat) * (m - 1) := by
  unfold sampleInsertions
  rw [List.filter_flatMap]
  simp only [List_filter_replicate]
  rw [List.length_flatMap]
  have hmap : (List.finRange (2 * m)).map (fun s : Fin (2 * m) =>
      (if decide (x s < x r) then List.replicate (m - 1) (x s) else []).length) =
      (List.finRange (2 * m)).map (fun s : Fin (2 * m) => if x s < x r then m - 1 else 0) := by
    apply List.map_congr_left
    intro s _
    by_cases hs : x s < x r <;> simp [hs]
  rw [hmap]
  rw [List_sum_finRange_map (fun s : Fin (2 * m) => if x s < x r then m - 1 else 0)]
  calc
    (∑ s : Fin (2 * m), (if x s < x r then m - 1 else 0))
        = ∑ s : Fin (2 * m), (m - 1) * (if x s < x r then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro s _
            by_cases hs : x s < x r <;> simp [hs]
    _ = (m - 1) * ∑ s : Fin (2 * m), (if x s < x r then 1 else 0) := by
            rw [Finset.mul_sum]
    _ = (m - 1) * (Finset.univ.filter (fun s : Fin (2 * m) => x s < x r)).card := by
            congr 1
            rw [Finset.card_filter]
    _ = (m - 1) * (Finset.univ.filter (fun s : Fin (2 * m) => (s : Nat) < (r : Nat))).card := by
            congr 1
            have hf : Finset.univ.filter (fun s : Fin (2 * m) => x s < x r) =
                Finset.univ.filter (fun s : Fin (2 * m) => (s : Nat) < (r : Nat)) := by
              ext s
              simp only [Finset.mem_filter]
              have hiff : x s < x r ↔ (s : Nat) < (r : Nat) :=
                (hx.lt_iff_lt.trans Fin.lt_iff_val_lt_val)
              exact ⟨fun h => ⟨Finset.mem_univ _, hiff.mp h.2⟩,
                fun h => ⟨Finset.mem_univ _, hiff.mpr h.2⟩⟩
            rw [hf]
    _ = (m - 1) * (r : Nat) := by
            rw [card_fin_below (2 * m) (r : Nat) (by omega)]
    _ = (r : Nat) * (m - 1) := by rw [Nat.mul_comm]
end ColomboGeneralK2.Odd
