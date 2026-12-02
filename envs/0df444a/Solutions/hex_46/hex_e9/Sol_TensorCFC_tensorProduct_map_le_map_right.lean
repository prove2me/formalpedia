-- Prove2me | solution 1 for TensorCFC.tensorProduct_map_le_map_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:41:17.215517+00:00
-- url     : https://prove2.me/submissions/2f9d70db-0115-4204-943d-663e058442cf

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂]
namespace TensorCFC
theorem _root_.solution
    (A : L ℋ₁) (hA : 0 ≤ A) {B D : L ℋ₂} (hBD : B ≤ D) :
    tensorMapRightₗ A B ≤ tensorMapRightₗ A D := by
  have hpos : 0 ≤ tensorMapRightₗ A (D - B) :=
    map_nonneg_of_nonneg A (D - B) hA (sub_nonneg.mpr hBD)
  rw [map_sub] at hpos
  exact sub_nonneg.mp hpos
end TensorCFC
