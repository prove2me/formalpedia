-- Prove2me | solution 1 for TensorCFC.mem_spectrum_real_of_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:44:20.124157+00:00
-- url     : https://prove2.me/submissions/edf02960-3966-4286-8706-2a2aa4f84491

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Theorems.hex_46.hex_e9.Thm_TensorCFC_tensorProduct_map_le_map_right
attribute [local gcongr] TensorCFC.tensorProduct_map_le_map_right

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
namespace TensorCFC
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : B ℋ} {v : ℋ} {μ : ℝ} (hv0 : v ≠ 0) (hv : A v = (μ : ℂ) • v) :
    μ ∈ spectrum ℝ A := by
  have hev : Module.End.HasEigenvalue (A : L ℋ) (μ : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]; exact hv
  have hmem : (μ : ℂ) ∈ spectrum ℂ A := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact hev.mem_spectrum
  letI : IsScalarTower ℝ ℂ (B ℋ) :=
    RestrictScalars.isScalarTower ℝ ℂ (B ℋ)
  rw [← spectrum.preimage_algebraMap ℂ]
  simpa using hmem
end TensorCFC
