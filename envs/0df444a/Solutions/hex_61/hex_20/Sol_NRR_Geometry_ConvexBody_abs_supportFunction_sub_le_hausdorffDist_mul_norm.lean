-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.abs_supportFunction_sub_le_hausdorffDist_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:39:04.335051+00:00
-- url     : https://prove2.me/submissions/e19957a1-f7ef-43f1-b5f3-39b2948ad162

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction



set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K L : ConvexBody E) (u : E) :
    |supportFunction K u - supportFunction L u| ≤
      Metric.hausdorffDist (K : Set E) (L : Set E) * ‖u‖ := by
  refine' abs_sub_le_iff.mpr ⟨ _, _ ⟩;
  · -- By definition of $d_H$, we know that for any $x \in K$, $d(x, L) \leq d_H(K, L)$.
    have h_dist_le : ∀ x ∈ K.carrier, Metric.infDist x L.carrier ≤ Metric.hausdorffDist K.carrier L.carrier := by
      intro x hx;
      apply Metric.infDist_le_hausdorffDist_of_mem hx;
      grind +suggestions;
    obtain ⟨ x, hx, hx' ⟩ := K.exists_supportPoint u;
    -- Since $L$ is compact and nonempty, there exists $y \in L$ such that $dist x y = Metric.infDist x L.carrier$.
    obtain ⟨ y, hy, hy' ⟩ : ∃ y ∈ L.carrier, dist x y = Metric.infDist x L.carrier := by
      have := L.isCompact.exists_infDist_eq_dist ( L.nonempty ) x; aesop;
    have h_inner_le : inner ℝ (x - y) u ≤ ‖x - y‖ * ‖u‖ := by
      exact real_inner_le_norm _ _;
    simp_all +decide [ dist_eq_norm, inner_sub_left ];
    exact h_inner_le.trans ( add_le_add ( mul_le_mul_of_nonneg_right ( h_dist_le x hx ) ( norm_nonneg u ) ) ( L.inner_le_supportFunction hy ) );
  · obtain ⟨ x, hx, hx' ⟩ := L.exists_supportPoint u;
    -- Since $x \in L$, we have $\text{dist}(x, K) \leq \text{hausdorffDist}(L, K)$.
    have h_dist : Metric.infDist x K.carrier ≤ Metric.hausdorffDist L.carrier K.carrier := by
      apply Metric.infDist_le_hausdorffDist_of_mem hx;
      have h_bounded : Bornology.IsBounded (L.carrier : Set E) ∧ Bornology.IsBounded (K.carrier : Set E) := by
        exact ⟨ L.isCompact.isBounded, K.isCompact.isBounded ⟩;
      have h_nonempty : (L.carrier : Set E).Nonempty ∧ (K.carrier : Set E).Nonempty := by
        exact ⟨ ⟨ x, hx ⟩, K.nonempty ⟩;
      grind +suggestions;
    -- Since $K$ is compact and nonempty, there exists $y \in K$ such that $\text{dist}(x, y) = \text{infDist}(x, K)$.
    obtain ⟨ y, hy, hy' ⟩ : ∃ y ∈ K.carrier, dist x y = Metric.infDist x K.carrier := by
      have := K.isCompact.exists_infDist_eq_dist ( K.nonempty ) x; aesop;
    -- Using the triangle inequality and the definition of the support function, we have:
    have h_triangle : inner ℝ x u - inner ℝ y u ≤ ‖x - y‖ * ‖u‖ := by
      simpa [ inner_sub_left ] using abs_le.mp ( abs_real_inner_le_norm ( x - y ) u ) |>.2;
    simp_all +decide [ dist_eq_norm, Metric.hausdorffDist_comm ];
    exact h_triangle.trans ( add_le_add ( mul_le_mul_of_nonneg_right h_dist ( norm_nonneg u ) ) ( ConvexBody.inner_le_supportFunction K hy ) )
end NRR.Geometry.ConvexBody
