-- Prove2me | solution 1 for TunnellMap.generatorWitness_with_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:21:26.361803+00:00
-- url     : https://prove2.me/submissions/83fffb36-e4c4-45c1-b221-3d5d49893760

import Definitions.hex_10.hex_92.Def_TunnellMap_MidpointRecord
import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_9d.hex_57.Def_TunnellMap_QuadraticRoots
import Definitions.hex_b6.hex_92.Def_TunnellMap_TauLattice
import Definitions.hex_4c.hex_10.Def_TunnellMap_GeneratorRecovery
import Theorems.hex_16.hex_8d.Thm_TunnellMap_preferred_half_norm_lt
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_84.hex_91.Thm_TunnellMap_OrthogonalFrame_affine_coset
import Theorems.hex_5f.hex_9d.Thm_TunnellMap_OrthogonalFrame_affine_norm_root_certificate
import Theorems.hex_a2.hex_d5.Thm_TunnellMap_OrthogonalFrame_short_interval_identity
import Theorems.hex_77.hex_cc.Thm_TunnellMap_assemble_inl
import Theorems.hex_64.hex_e0.Thm_TunnellMap_assemble_inr
import Theorems.hex_f0.hex_dd.Thm_TunnellMap_directionKey_negTriple
import Theorems.hex_9c.hex_34.Thm_TunnellMap_directionKey_primitiveDirection
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_83.hex_08.Thm_TunnellMap_minusVector_neg_source
import Theorems.hex_9c.hex_a1.Thm_TunnellMap_minusVector_neg_target
import Theorems.hex_08.hex_8e.Thm_TunnellMap_odd_third_ne_zero
import Theorems.hex_8f.hex_a5.Thm_TunnellMap_plusVector_neg_source
import Theorems.hex_9b.hex_55.Thm_TunnellMap_plusVector_neg_target
import Theorems.hex_4c.hex_45.Thm_TunnellMap_polynomialTriple_neg
import Theorems.hex_02.hex_7b.Thm_TunnellMap_polynomialTriple_triplePolynomial
import Theorems.hex_0d.hex_ec.Thm_TunnellMap_primitiveDirection_idem
import Theorems.hex_83.hex_a4.Thm_TunnellMap_primitiveDirection_negTriple
import Theorems.hex_53.hex_c2.Thm_TunnellMap_primitiveDirection_two_vsmul
import Theorems.hex_a3.hex_3c.Thm_TunnellMap_primitivePartTriple_negTriple
import Theorems.hex_71.hex_81.Thm_TunnellMap_primitivePartTriple_two_vsmul
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_92.hex_1c.Thm_TunnellMap_qForm_pos_of_ne_zero
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
import Theorems.hex_5b.hex_f8.Thm_TunnellMap_qForm_vsmul
import Theorems.hex_6e.hex_c0.Thm_TunnellMap_representativeEdgeKey_neg_source
import Theorems.hex_16.hex_5e.Thm_TunnellMap_representativeEdgeKey_neg_target
import Theorems.hex_1d.hex_7b.Thm_TunnellMap_residualSourceLift_neg
import Theorems.hex_bd.hex_d8.Thm_TunnellMap_residualTargetLift_neg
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
attribute [local simp] TunnellMap.assemble_inl
attribute [local simp] TunnellMap.assemble_inr
attribute [local simp] TunnellMap.directionKey_negTriple
attribute [local simp] TunnellMap.directionKey_primitiveDirection
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.minusVector_neg_source
attribute [local simp] TunnellMap.minusVector_neg_target
attribute [local simp] TunnellMap.plusVector_neg_source
attribute [local simp] TunnellMap.plusVector_neg_target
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
attribute [local simp] TunnellMap.qForm_vsmul
attribute [local simp] TunnellMap.representativeEdgeKey_neg_source
attribute [local simp] TunnellMap.representativeEdgeKey_neg_target
attribute [local simp] TunnellMap.residualSourceLift_neg
attribute [local simp] TunnellMap.residualTargetLift_neg
attribute [local simp] TunnellMap.tripleContent_negTriple
attribute [local simp] TunnellMap.tripleContent_orientDirection
attribute [local simp] TunnellMap.tripleContent_primitiveDirection
attribute [local simp] TunnellMap.tripleContent_primitivePartTriple
attribute [local simp] TunnellMap.triplePolynomial_coeff_one
attribute [local simp] TunnellMap.triplePolynomial_coeff_two
attribute [local simp] TunnellMap.triplePolynomial_coeff_zero
attribute [local simp] TunnellMap.triplePolynomial_negTriple
attribute [local simp] TunnellMap.triplePolynomial_vsmul



set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hn : Odd n) (hnpos : 0 < n)
    (s : BResidual n) (t : AResidual n) (R : PreferredMidpointRecord s t)
    (F : OrthogonalFrame (tau (residualSourceLift s))) :
    ∃ W : GeneratorWitness s t R, W.frame = F := by
  let E := residualSourceLift s
  let d := R.direction
  let A := qForm d
  let q := R.multiplier
  let r := tau d
  have hdne : d ≠ ⟨0, 0, 0⟩ := odd_third_ne_zero R.direction_third_odd
  have hApos : 0 < A := qForm_pos_of_ne_zero hdne
  have hpNorm : dot (tau E) (tau E) = n := by
    rw [qForm_tau]
    simp [E, residualSourceLift]
  have hdot : dot (tau E) r = q * A := by
    calc
      dot (tau E) r = qBilinear E d := by
        simp [r, qBilinear]
      _ = q * qForm d := R.bilinear
      _ = q * A := rfl
  obtain ⟨ab, hab, _habUnique⟩ := F.affine_coset (q * A) r hdot
  let a := ab.1
  let b := ab.2
  have haffine : r = linComb3 a b (q * A) F.e₁ F.e₂ F.z := by
    simpa [a, b] using hab
  have hrnorm : dot r r = A := by
    simpa [r, A] using qForm_tau d
  obtain ⟨u, huSquare, huLinear⟩ :=
    (F.affine_norm_root_certificate A q a b).mp (by
      rw [← haffine]
      exact hrnorm)
  have hDnonneg : 0 ≤ F.halfDiscriminant A q b := by
    rw [← huSquare]
    exact sq_nonneg u
  have hshort := F.short_interval_identity A q b
  rw [hpNorm] at hshort
  dsimp at hshort
  have hnDnonneg : 0 ≤ n * F.halfDiscriminant A q b :=
    mul_nonneg (le_of_lt hnpos) hDnonneg
  have hwindow :
      let α := dot F.e₁ F.e₁
      let β := dot F.e₁ F.e₂
      let δ := dot F.z F.e₁
      let ε := dot F.z F.e₂
      let K := β * δ - α * ε
      let M := A * (n - q ^ 2 * A)
      (n * b - q * A * K) ^ 2 ≤ α * M := by
    dsimp
    nlinarith
  refine ⟨{
    frame := F
    A := A
    q := q
    r := r
    a := a
    b := b
    u := u
    A_eq := rfl
    q_eq := rfl
    r_eq := rfl
    A_pos := hApos
    A_bound := R.direction_bound
    q_odd := R.multiplier_odd
    q_range := preferred_half_norm_lt hn R
    r_tau_parity := tau_mem d
    affine_coordinates := haffine
    affine_norm := hrnorm
    root_certificate := ⟨huSquare, huLinear⟩
    short_window := hwindow }, rfl⟩
end TunnellMap
