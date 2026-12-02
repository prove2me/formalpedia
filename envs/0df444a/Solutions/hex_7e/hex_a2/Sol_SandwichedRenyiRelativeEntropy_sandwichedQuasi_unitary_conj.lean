-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedQuasi_unitary_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:30:16.333676+00:00
-- url     : https://prove2.me/submissions/392c2d2c-bb0c-4944-85f0-9de510ca996f

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Theorems.hex_5c.hex_47.Thm_SandwichedRenyiRelativeEntropy_trace_unitary_conj
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section JointConvexity
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
variable [Nontrivial ℋ]
end JointConvexity
section UnitaryInvariance
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal
private lemma rpow_unitary_conj (U : unitary (L ℋ)) (A : L ℋ) (p : ℝ) :
    CFC.rpow ((U : L ℋ) * A * (star U : L ℋ)) p =
      (U : L ℋ) * CFC.rpow A p * (star U : L ℋ) := by
  letI : IsScalarTower ℝ≥0 ℂ (L ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  let ψ := Unitary.conjStarAlgAut ℂ (L ℋ) U
  simp only [CFC.rpow]
  let f : ℝ≥0 → ℝ≥0 := fun x => x ^ p
  change cfc f (ψ A) = ψ (cfc f A)
  have hnn : (0 : L ℋ) ≤ ψ A ↔ (0 : L ℋ) ≤ A := by
    conv_lhs => rw [show (0 : L ℋ) = ψ 0 from (map_zero ψ).symm]
    exact OrderIsoClass.map_le_map_iff ψ
  have hspec : spectrum ℝ≥0 (ψ A) = spectrum ℝ≥0 A :=
    AlgEquiv.spectrum_eq (ψ.restrictScalars ℝ≥0).toAlgEquiv A
  by_cases h : (0 ≤ A) ∧ ContinuousOn f (spectrum ℝ≥0 A)
  · exact (StarAlgHomClass.map_cfc (R := ℝ≥0) (S := ℂ) ψ f A h.2
      (map_continuous ψ) h.1 (hnn.mpr h.1)).symm
  · rw [cfc_apply_of_not_and A h, map_zero, cfc_apply_of_not_and]
    rwa [hnn, hspec]
end UnitaryInvariance
section TensorMultiplicativity
open QuantumChannel TensorProduct
universe u₁ u₂
variable {ℋ₁ : Type u₁} {ℋ₂ : Type u₂} [Qudit ℋ₁] [Qudit ℋ₂]
end TensorMultiplicativity
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (α : ℝ) (ρ σ : L ℋ) (U : unitary (L ℋ)) :
    sandwichedQuasi α ((U : L ℋ) * ρ * (star U : L ℋ))
        ((U : L ℋ) * σ * (star U : L ℋ)) =
      sandwichedQuasi α ρ σ := by
  let ψ := Unitary.conjStarAlgAut ℂ (L ℋ) U
  change sandwichedQuasi α (ψ ρ) (ψ σ) = sandwichedQuasi α ρ σ
  rw [sandwichedQuasi_eq_direct, sandwichedQuasi_eq_direct]
  set β := (1 - α) / (2 * α)
  set P := CFC.rpow σ β
  rw [show CFC.rpow (ψ σ) β = ψ (CFC.rpow σ β) from rpow_unitary_conj U σ β]
  have h_inner : ψ P * ψ ρ * ψ P = ψ (P * ρ * P) := by
    simp only [map_mul]
  rw [h_inner, show CFC.rpow (ψ (P * ρ * P)) α = ψ (CFC.rpow (P * ρ * P) α)
    from rpow_unitary_conj U (P * ρ * P) α]
  exact trace_unitary_conj _ U
end SandwichedRenyiRelativeEntropy
