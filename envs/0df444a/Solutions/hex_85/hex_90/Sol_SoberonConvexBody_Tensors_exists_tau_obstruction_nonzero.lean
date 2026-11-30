-- Prove2me | solution 1 for SoberonConvexBody.Tensors.exists_tau_obstruction_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:09:59.264674+00:00
-- url     : https://prove2.me/submissions/c5f604dc-747d-45ec-abb9-2ed376bbefbd

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Theorems.hex_02.hex_b0.Thm_SoberonConvexBody_Tensors_isOpen_tensorZeroNeighborhood
import Theorems.hex_c0.hex_91.Thm_SoberonConvexBody_Tensors_zero_mem_tensorZeroNeighborhood
import Theorems.hex_51.hex_c1.Thm_SoberonConvexBody_Tensors_obstruction_ne_zero_in_zeroNeighborhood
import Theorems.hex_51.hex_f6.Thm_SoberonConvexBody_Tensors_isCompact_onFrames
import Theorems.hex_bc.hex_ad.Thm_SoberonConvexBody_Tensors_continuous_obstruction
import Theorems.hex_7f.hex_62.Thm_SoberonConvexBody_Tensors_continuous_tensorPerturbation
import Theorems.hex_0f.hex_df.Thm_SoberonConvexBody_Tensors_obstruction_affine_parameter

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution :
    ∃ tau : Real, 0 < tau ∧
      ∀ q : Fin 4 -> E4, IsONFrame q -> obstruction tau q ≠ 0 := by
  let S : Set (Fin 4 -> E4) := {q | IsONFrame q}
  let T : Set (Fin 4 -> E4) := S ∩ tensorZeroNeighborhoodᶜ
  have hS : IsCompact S := isCompact_onFrames
  have hT : IsCompact T := by
    apply hS.of_isClosed_subset
    · exact hS.isClosed.inter isOpen_tensorZeroNeighborhood.isClosed_compl
    · exact Set.inter_subset_left
  have hpos : ∀ q ∈ T, 0 < norm (obstruction 0 q) := by
    intro q hq
    apply norm_pos_iff.mpr
    intro hz
    exact hq.2 (zero_mem_tensorZeroNeighborhood q hq.1 hz)
  obtain ⟨m, hm, hmin⟩ := hT.exists_forall_le'
    (continuous_obstruction 0).norm.continuousOn hpos
  have hb : BddAbove ((fun q => norm (tensorPerturbation q)) '' S) :=
    hS.bddAbove_image continuous_tensorPerturbation.norm.continuousOn
  obtain ⟨b, hb⟩ := hb
  let K : Real := max 1 b
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ q ∈ S, norm (tensorPerturbation q) ≤ K := by
    intro q hq
    exact (hb ⟨q, hq, rfl⟩).trans (le_max_right _ _)
  let tau : Real := min (1 / 8) (m / (2 * K))
  have ht : 0 < tau := lt_min (by norm_num) (div_pos hm (mul_pos (by norm_num) hK))
  have ht' : tau < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htK : tau * K ≤ m / 2 := by
    calc
      tau * K ≤ (m / (2 * K)) * K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = m / 2 := by field_simp [hK.ne']
  refine ⟨tau, ht, ?_⟩
  intro q hq
  by_cases hgood : q ∈ tensorZeroNeighborhood
  · exact obstruction_ne_zero_in_zeroNeighborhood tau q ht ht' hgood
  · intro hz
    have hmq : m ≤ norm (obstruction 0 q) := hmin q ⟨hq, hgood⟩
    have hnorm : norm (obstruction tau q - obstruction 0 q) =
        |tau| * norm (tensorPerturbation q) := by
      rw [obstruction_affine_parameter, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [hz, zero_sub, norm_neg, abs_of_pos ht] at hnorm
    have hle := mul_le_mul_of_nonneg_left (hbound q hq) ht.le
    linarith
end SoberonConvexBody.Tensors
