-- Prove2me | solution 1 for TensorCFC.rpow_tensorProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:14.887095+00:00
-- url     : https://prove2.me/submissions/f33efca2-5f5f-466f-a913-248469504a85

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Theorems.hex_46.hex_e9.Thm_TensorCFC_tensorProduct_map_le_map_right
import Theorems.hex_4a.hex_17.Thm_TensorCFC_rpow_apply_eigenvector_linear
attribute [local gcongr] TensorCFC.tensorProduct_map_le_map_right

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
attribute [local instance] tensorCFCInst tensorNSCInst
namespace TensorCFC
theorem _root_.solution (A : L ℋ₁) (B : L ℋ₂) (p : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CFC.rpow (TensorProduct.map A B) p = TensorProduct.map (CFC.rpow A p) (CFC.rpow B p) := by
  haveI : IsScalarTower ℝ ℂ (L ℋ₁) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ₁)
  haveI : IsScalarTower ℝ ℂ (L ℋ₂) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ₂)
  haveI : IsScalarTower ℝ ℂ (L (ℋ₁ ⊗[ℂ] ℋ₂)) :=
    RestrictScalars.isScalarTower ℝ ℂ (L (ℋ₁ ⊗[ℂ] ℋ₂))
  have hA_pos := (LinearMap.nonneg_iff_isPositive A).mp hA
  have hB_pos := (LinearMap.nonneg_iff_isPositive B).mp hB
  let eA := hA_pos.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ₁) rfl
  let eB := hB_pos.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ₂) rfl
  let eigA := hA_pos.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ₁) rfl
  let eigB := hB_pos.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ₂) rfl
  have hAB : 0 ≤ (TensorProduct.map A B : L (ℋ₁ ⊗[ℂ] ℋ₂)) :=
    map_nonneg_of_nonneg A B hA hB
  apply (eA.toBasis.tensorProduct eB.toBasis).ext
  intro ⟨i, j⟩
  have hA_eig : A (eA i) = (algebraMap ℝ ℂ (eigA i)) • eA i := by
    rw [RCLike.algebraMap_eq_ofReal]
    exact hA_pos.isSymmetric.apply_eigenvectorBasis _ i
  have hB_eig : B (eB j) = (algebraMap ℝ ℂ (eigB j)) • eB j := by
    rw [RCLike.algebraMap_eq_ofReal]
    exact hB_pos.isSymmetric.apply_eigenvectorBasis _ j
  have hA_spec : eigA i ∈ spectrum ℝ A := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ), Set.mem_preimage]
    exact (hA_pos.isSymmetric.hasEigenvalue_eigenvalues _ i).mem_spectrum
  have hB_spec : eigB j ∈ spectrum ℝ B := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ), Set.mem_preimage]
    exact (hB_pos.isSymmetric.hasEigenvalue_eigenvalues _ j).mem_spectrum
  have hAB_eig : TensorProduct.map A B (eA i ⊗ₜ eB j) =
      (algebraMap ℝ ℂ (eigA i * eigB j)) • (eA i ⊗ₜ eB j) := by
    rw [map_tmul, hA_eig, hB_eig, TensorProduct.smul_tmul_smul, ← map_mul]
  have hAB_spec : eigA i * eigB j ∈ spectrum ℝ (TensorProduct.map A B) := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ), Set.mem_preimage]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hAB_eig, by
        intro hzero
        exact (eA.toBasis.tensorProduct eB.toBasis).ne_zero (i, j)
          ((eA.toBasis.tensorProduct_apply eB.toBasis i j).trans hzero)⟩).mem_spectrum
  rw [eA.toBasis.tensorProduct_apply]
  change CFC.rpow (TensorProduct.map A B) p (eA i ⊗ₜ eB j) =
    TensorProduct.map (CFC.rpow A p) (CFC.rpow B p) (eA i ⊗ₜ eB j)
  erw [rpow_apply_eigenvector_linear (TensorProduct.map A B) hAB p _ _ hAB_eig hAB_spec]
  rw [map_tmul,
    rpow_apply_eigenvector_linear A hA p _ _ hA_eig hA_spec,
    rpow_apply_eigenvector_linear B hB p _ _ hB_eig hB_spec,
    TensorProduct.smul_tmul_smul, ← map_mul,
    Real.mul_rpow (hA_pos.nonneg_eigenvalues rfl i) (hB_pos.nonneg_eigenvalues rfl j)]
end TensorCFC
