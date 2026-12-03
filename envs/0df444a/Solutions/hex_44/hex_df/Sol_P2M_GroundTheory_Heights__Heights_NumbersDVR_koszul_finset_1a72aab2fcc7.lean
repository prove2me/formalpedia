-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_koszul_finset_1a72aab2fcc7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T04:50:22.548152+00:00
-- url     : https://prove2.me/submissions/3f1f1c11-910d-4ce4-92ef-bd1e5427618a

import Mathlib
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_62.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMixedDiffLinear
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_78.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionKoszul
import Theorems.hex_2e.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_rename_pairCollapse_idem_785cf95a1311
import Theorems.hex_dd.hex_71.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_rename_pairCollapse_pairDiff_ea9d7bad31c8
import Theorems.hex_e1.hex_84.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairDiff_ne_zero_b4a2d99b2833
import Theorems.hex_13.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_sub_rename_pairCollapse_8cd8591a2ddc
import Theorems.hex_a8.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_sum_pairDiff_koszul_778ad1ac75eb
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (s : Finset (Fin n)) :
    ∀ G : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ, (∀ i, i ∉ s → G i = 0) →
      ∑ i, pairDiff i * G i = 0 →
      ∃ K : Fin n → Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ,
        (∀ i j, K i j = -K j i) ∧ ∀ i, G i = ∑ j, pairDiff j * K i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro G hG _
    exact ⟨0, fun _ _ => by simp, fun i => by simp [hG i (Finset.notMem_empty i)]⟩
  | insert p s hp ih =>
    intro G hG hrel
    choose Q hQ using fun i => exists_sub_rename_pairCollapse p (G i)
    let M : Fin n → Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ := fun i j =>
      if i ∈ s ∧ j = p then Q i else if i = p ∧ j ∈ s then -Q j else 0
    have hM : ∀ i j, M i j = -M j i := by
      intro i j
      simp only [M]
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases hip : i = p <;>
        by_cases hjp : j = p <;> simp_all
    let G' : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ := fun i => G i - ∑ j, pairDiff j * M i j
    have hrel' : ∑ i, pairDiff i * G' i = 0 := by
      simp only [G', mul_sub, Finset.sum_sub_distrib, hrel, sum_pairDiff_koszul M hM, sub_self]

    have hs : ∀ i ∈ s, G' i = rename (pairCollapse p) (G i) := by
      intro i hi
      have hip : i ≠ p := fun h => hp (h ▸ hi)
      have hsum : ∑ j, pairDiff j * M i j = pairDiff p * Q i := by
        simp [M, hi, hip]
      simp only [G', hsum]
      linear_combination hQ i
    have hout : ∀ i, i ∉ insert p s → G' i = 0 := by
      intro i hi
      rw [Finset.mem_insert, not_or] at hi
      have hsum : ∑ j, pairDiff j * M i j = 0 := by
        simp [M, hi.1, hi.2]
      simp only [G', hsum, hG i (by rw [Finset.mem_insert, not_or]; exact hi), sub_zero]

    have hcol : ∑ i, (if i = p then 0 else pairDiff i * G' i) = 0 := by
      have h := congrArg (rename (pairCollapse p)) hrel'
      rw [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
      rw [map_mul, rename_pairCollapse_pairDiff]
      by_cases hip : i = p
      · simp [hip]
      · rw [if_neg hip, if_neg hip]
        by_cases hi : i ∈ s
        · rw [hs i hi, rename_pairCollapse_idem]
        · rw [hout i (by rw [Finset.mem_insert, not_or]; exact ⟨hip, hi⟩), map_zero]
    have hp0 : G' p = 0 := by
      have hsplit : ∑ i, pairDiff i * G' i =
          ∑ i, (if i = p then 0 else pairDiff i * G' i) +
            ∑ i, (if i = p then pairDiff p * G' p else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hip : i = p
        · subst hip
          simp
        · simp [hip]
      rw [hrel', hcol, zero_add, Finset.sum_ite_eq', if_pos (Finset.mem_univ p)] at hsplit
      rcases mul_eq_zero.mp hsplit.symm with h | h
      · exact absurd h (pairDiff_ne_zero p)
      · exact h
    obtain ⟨K', hK'a, hK'⟩ := ih G' (fun i hi => by
      by_cases hip : i = p
      · rw [hip, hp0]
      · exact hout i (by rw [Finset.mem_insert, not_or]; exact ⟨hip, hi⟩)) hrel'
    refine ⟨K' + M, fun i j => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply]
      rw [hK'a i j, hM i j, neg_add]
    · have h := hK' i
      simp only [G'] at h
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← h, sub_add_cancel]
end GroundTheory.Heights₂.Heights.NumbersDVR
