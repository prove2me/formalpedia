-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_degree_one_cell_eq_chart_update_d70bc2219aac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:48.813745+00:00
-- url     : https://prove2.me/submissions/f1bef320-5762-4691-902b-ac317e2510a3

import Mathlib
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc mIdealOver
  chartRingOver quotPart secOver GlobalSectionsComparisonStatement)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
theorem _root_.solution (J : Cell K ι 1) : ∃ (c : ∀ k, ι k) (k : K) (b : ι k), c k < b ∧
    J.1 = Function.update (chart c) k {c k, b} := by
  have hpos : ∀ l, 1 ≤ (J.1 l).card := fun l => (J.2.1 l).card_pos
  obtain ⟨k, hk⟩ : ∃ k, (J.1 k).card - 1 ≠ 0 := by
    by_contra h
    push Not at h
    have := J.2.2
    rw [Finset.sum_eq_zero fun l _ => h l] at this
    exact absurd this (by norm_num)
  have hle : ∀ l, (J.1 l).card - 1 ≤ 1 := fun l =>
    le_of_le_of_eq (Finset.single_le_sum (f := fun l => (J.1 l).card - 1) (fun l _ => Nat.zero_le _)
      (Finset.mem_univ l)) J.2.2
  have hk2 : (J.1 k).card = 2 := by have := hle k; have := hpos k; omega
  have hl1 : ∀ l, l ≠ k → (J.1 l).card = 1 := by
    intro l hl
    have hsum : (J.1 l).card - 1 + ((J.1 k).card - 1) ≤ 1 :=
      calc (J.1 l).card - 1 + ((J.1 k).card - 1) = ∑ x ∈ {l, k}, ((J.1 x).card - 1) :=
          (Finset.sum_pair (f := fun x => (J.1 x).card - 1) hl).symm
        _ ≤ ∑ x, ((J.1 x).card - 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = 1 := J.2.2
    have := hpos l
    omega
  have hlt : (J.1 k).min' (J.2.1 k) < (J.1 k).max' (J.2.1 k) := Finset.min'_lt_max'_of_card _ (by omega)
  refine ⟨fun l => (J.1 l).min' (J.2.1 l), k, (J.1 k).max' (J.2.1 k), hlt, funext fun l => ?_⟩
  by_cases hl : l = k
  · subst hl
    rw [Function.update_self]
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.min'_mem _ _
      · exact Finset.max'_mem _ _
    · simp only [hk2, Finset.card_pair hlt.ne, le_refl]
  · rw [Function.update_of_ne hl]
    show J.1 l = {(J.1 l).min' (J.2.1 l)}
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨Finset.min'_mem _ _, fun x hx => Finset.card_le_one.mp (hl1 l hl).le x hx _ (Finset.min'_mem _ _)⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
