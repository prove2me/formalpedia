-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:30:27.56961+00:00
-- url     : https://prove2.me/submissions/e74964d2-f7fa-4ab1-baff-f18a68c56458

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Theorems.hex_b5.hex_bf.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_tensor
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open QuantumChannel TensorProduct
universe u₁ u₂
variable {ℋ₁ : Type u₁} {ℋ₂ : Type u₂} [Qudit ℋ₁] [Qudit ℋ₂]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (α : ℝ) (ρ₁ σ₁ : L ℋ₁) (ρ₂ σ₂ : L ℋ₂)
    (hρ₁ : 0 ≤ ρ₁) (hσ₁ : 0 ≤ σ₁) (hρ₂ : 0 ≤ ρ₂) (hσ₂ : 0 ≤ σ₂)
    (hQ₁ : (sandwichedQuasi α ρ₁ σ₁).re ≠ 0)
    (hQ₂ : (sandwichedQuasi α ρ₂ σ₂).re ≠ 0)
    (hT₁ : (Tr ρ₁).re ≠ 0) (hT₂ : (Tr ρ₂).re ≠ 0) :
    sandwichedRenyiDiv α (TensorProduct.map ρ₁ ρ₂ : L (ℋ₁ ⊗[ℂ] ℋ₂))
        (TensorProduct.map σ₁ σ₂) =
      sandwichedRenyiDiv α ρ₁ σ₁ + sandwichedRenyiDiv α ρ₂ σ₂ := by
  have hQ₁im : (sandwichedQuasi α ρ₁ σ₁).im = 0 :=
    (Complex.nonneg_iff.mp
      ((LinearMap.nonneg_iff_isPositive _).mp CFC.rpow_nonneg).trace_nonneg).2.symm
  have hQ₂im : (sandwichedQuasi α ρ₂ σ₂).im = 0 :=
    (Complex.nonneg_iff.mp
      ((LinearMap.nonneg_iff_isPositive _).mp CFC.rpow_nonneg).trace_nonneg).2.symm
  have hT₁im : (Tr ρ₁).im = 0 :=
    (Complex.nonneg_iff.mp ((LinearMap.nonneg_iff_isPositive ρ₁).mp hρ₁).trace_nonneg).2.symm
  have hT₂im : (Tr ρ₂).im = 0 :=
    (Complex.nonneg_iff.mp ((LinearMap.nonneg_iff_isPositive ρ₂).mp hρ₂).trace_nonneg).2.symm
  unfold sandwichedRenyiDiv
  rw [sandwichedQuasi_tensor α ρ₁ σ₁ ρ₂ σ₂ hρ₁ hσ₁ hρ₂ hσ₂,
    LinearMap.trace_tensorProduct' ρ₁ ρ₂]
  have hre_mul_Q : (sandwichedQuasi α ρ₁ σ₁ * sandwichedQuasi α ρ₂ σ₂).re =
      (sandwichedQuasi α ρ₁ σ₁).re * (sandwichedQuasi α ρ₂ σ₂).re := by
    simp [Complex.mul_re, hQ₁im, hQ₂im]
  have hre_mul_T : ((Tr ρ₁) * (Tr ρ₂)).re = (Tr ρ₁).re * (Tr ρ₂).re := by
    simp [Complex.mul_re, hT₁im, hT₂im]
  rw [hre_mul_Q, hre_mul_T, mul_div_mul_comm, Real.log_mul
    (div_ne_zero hQ₁ hT₁) (div_ne_zero hQ₂ hT₂), mul_add]
end SandwichedRenyiRelativeEntropy
