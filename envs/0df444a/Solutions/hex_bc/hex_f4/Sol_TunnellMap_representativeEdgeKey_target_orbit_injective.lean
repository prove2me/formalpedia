-- Prove2me | solution 1 for TunnellMap.representativeEdgeKey_target_orbit_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:40:50.3438+00:00
-- url     : https://prove2.me/submissions/20e694a9-9322-4eb6-9e99-0d52fd6c60ed

import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
import Definitions.hex_42.hex_33.Def_TunnellMap_GloballyRankedExistence
import Definitions.hex_4a.hex_05.Def_TunnellMap_ProjectiveKey
import Theorems.hex_87.hex_32.Thm_TunnellMap_directionKey_eq_iff
import Theorems.hex_f0.hex_dd.Thm_TunnellMap_directionKey_negTriple
import Theorems.hex_61.hex_2c.Thm_TunnellMap_plusVector_ne_zero
import Theorems.hex_f4.hex_86.Thm_TunnellMap_minusVector_ne_zero
import Theorems.hex_fa.hex_02.Thm_TunnellMap_preferredVector_eq_plus_or_minus
import Theorems.hex_9c.hex_34.Thm_TunnellMap_directionKey_primitiveDirection
import Theorems.hex_44.hex_ec.Thm_TunnellMap_representativeEdgeKey_eq_preferred
import Theorems.hex_8f.hex_a5.Thm_TunnellMap_plusVector_neg_source
import Theorems.hex_83.hex_08.Thm_TunnellMap_minusVector_neg_source
import Theorems.hex_9b.hex_55.Thm_TunnellMap_plusVector_neg_target
import Theorems.hex_9c.hex_a1.Thm_TunnellMap_minusVector_neg_target
import Theorems.hex_6e.hex_c0.Thm_TunnellMap_representativeEdgeKey_neg_source
import Theorems.hex_16.hex_5e.Thm_TunnellMap_representativeEdgeKey_neg_target
import Theorems.hex_d2.hex_d6.Thm_TunnellMap_fixed_endpoint_line_unique
import Theorems.hex_bd.hex_d8.Thm_TunnellMap_residualTargetLift_neg
import Theorems.hex_4c.hex_d9.Thm_TunnellMap_residualSourceLift_injective
import Theorems.hex_1d.hex_7b.Thm_TunnellMap_residualSourceLift_neg
import Theorems.hex_e8.hex_ff.Thm_TunnellMap_preferred_fixed_target_line
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_4c.hex_45.Thm_TunnellMap_polynomialTriple_neg
import Theorems.hex_02.hex_7b.Thm_TunnellMap_polynomialTriple_triplePolynomial
import Theorems.hex_0d.hex_ec.Thm_TunnellMap_primitiveDirection_idem
import Theorems.hex_41.hex_36.Thm_TunnellMap_primitiveDirection_ne_zero
import Theorems.hex_83.hex_a4.Thm_TunnellMap_primitiveDirection_negTriple
import Theorems.hex_53.hex_c2.Thm_TunnellMap_primitiveDirection_two_vsmul
import Theorems.hex_a3.hex_3c.Thm_TunnellMap_primitivePartTriple_negTriple
import Theorems.hex_71.hex_81.Thm_TunnellMap_primitivePartTriple_two_vsmul
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
import Theorems.hex_e6.hex_6b.Thm_TunnellMap_tripleContent_negTriple
import Theorems.hex_84.hex_49.Thm_TunnellMap_tripleContent_orientDirection
import Theorems.hex_46.hex_de.Thm_TunnellMap_tripleContent_primitiveDirection
import Theorems.hex_c1.hex_be.Thm_TunnellMap_tripleContent_primitivePartTriple
import Theorems.hex_e4.hex_ac.Thm_TunnellMap_triplePolynomial_coeff_one
import Theorems.hex_da.hex_cb.Thm_TunnellMap_triplePolynomial_coeff_two
import Theorems.hex_01.hex_72.Thm_TunnellMap_triplePolynomial_coeff_zero
import Theorems.hex_9e.hex_fa.Thm_TunnellMap_triplePolynomial_negTriple
import Theorems.hex_14.hex_4f.Thm_TunnellMap_triplePolynomial_vsmul
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_at_left
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_symm_at_right
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.polynomialTriple_neg
attribute [local simp] TunnellMap.polynomialTriple_triplePolynomial
attribute [local simp] TunnellMap.primitiveDirection_idem
attribute [local simp] TunnellMap.primitiveDirection_negTriple
attribute [local simp] TunnellMap.primitiveDirection_two_vsmul
attribute [local simp] TunnellMap.primitivePartTriple_negTriple
attribute [local simp] TunnellMap.primitivePartTriple_two_vsmul
attribute [local simp] TunnellMap.qForm_aLift
attribute [local simp] TunnellMap.qForm_bLift
attribute [local simp] TunnellMap.qForm_tau
attribute [local simp] TunnellMap.tripleContent_negTriple
attribute [local simp] TunnellMap.tripleContent_orientDirection
attribute [local simp] TunnellMap.tripleContent_primitiveDirection
attribute [local simp] TunnellMap.tripleContent_primitivePartTriple
attribute [local simp] TunnellMap.triplePolynomial_coeff_one
attribute [local simp] TunnellMap.triplePolynomial_coeff_two
attribute [local simp] TunnellMap.triplePolynomial_coeff_zero
attribute [local simp] TunnellMap.triplePolynomial_negTriple
attribute [local simp] TunnellMap.triplePolynomial_vsmul


attribute [local simp] TunnellMap.directionKey_negTriple
attribute [local simp] TunnellMap.directionKey_primitiveDirection
attribute [local simp] TunnellMap.plusVector_neg_source
attribute [local simp] TunnellMap.minusVector_neg_source
attribute [local simp] TunnellMap.plusVector_neg_target
attribute [local simp] TunnellMap.minusVector_neg_target
attribute [local simp] TunnellMap.representativeEdgeKey_neg_source
attribute [local simp] TunnellMap.representativeEdgeKey_neg_target
attribute [local simp] TunnellMap.residualTargetLift_neg
attribute [local simp] TunnellMap.residualSourceLift_neg

set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {n : ℤ}
    (t : AResidual n) {s₁ s₂ : BResidual n}
    (hkey : representativeEdgeKey s₁ t = representativeEdgeKey s₂ t) :
    (bResidualInvolution n).orbit s₁ = (bResidualInvolution n).orbit s₂ := by
  rw [representativeEdgeKey_eq_preferred, representativeEdgeKey_eq_preferred] at hkey
  have hdir : primitiveDirection (preferredVector s₁ t) =
      primitiveDirection (preferredVector s₂ t) := directionKey_eq_iff.mp hkey
  obtain ⟨a, ha, hline₁⟩ := preferred_fixed_target_line s₁ t
  obtain ⟨b, hb, hline₂⟩ := preferred_fixed_target_line s₂ t
  rw [← hdir] at hline₂
  have hd : primitiveDirection (preferredVector s₁ t) ≠ ⟨0, 0, 0⟩ :=
    primitiveDirection_ne_zero (by
      rcases preferredVector_eq_plus_or_minus s₁ t with h | h
      · rw [h]; exact plusVector_ne_zero s₁ t
      · rw [h]; exact minusVector_ne_zero s₁ t)
  have hnorm₁ : qForm (residualSourceLift s₁) = qForm (residualTargetLift t) := by
    simp [residualSourceLift, residualTargetLift]
  have hnorm₂ : qForm (residualSourceLift s₂) = qForm (residualTargetLift t) := by
    simp [residualSourceLift, residualTargetLift]
  have horbit := fixed_endpoint_line_unique hnorm₁ hnorm₂ hd ha hb hline₁ hline₂
  let BI := bResidualInvolution n
  rcases horbit with hsame | hneg
  · have : s₂ = s₁ := residualSourceLift_injective hsame
    subst s₂
    rfl
  · have : s₂ = negBResidual s₁ := by
      apply residualSourceLift_injective
      simpa using hneg
    rw [this]
    exact (BI.orbit_neg s₁).symm
end TunnellMap
