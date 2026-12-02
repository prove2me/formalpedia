-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedQuasi_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:29:40.181465+00:00
-- url     : https://prove2.me/submissions/d6ce21ad-5bae-462a-9e58-d029b4d6a8ed

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
import Theorems.hex_4b.hex_51.Thm_TensorCFC_rpow_tensorProduct


set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open QuantumChannel TensorProduct
universe u₁ u₂
variable {ℋ₁ : Type u₁} {ℋ₂ : Type u₂} [Qudit ℋ₁] [Qudit ℋ₂]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (α : ℝ) (ρ₁ σ₁ : L ℋ₁) (ρ₂ σ₂ : L ℋ₂)
    (hρ₁ : 0 ≤ ρ₁) (hσ₁ : 0 ≤ σ₁) (hρ₂ : 0 ≤ ρ₂) (hσ₂ : 0 ≤ σ₂) :
    sandwichedQuasi α (TensorProduct.map ρ₁ ρ₂ : L (ℋ₁ ⊗[ℂ] ℋ₂))
        (TensorProduct.map σ₁ σ₂) =
      sandwichedQuasi α ρ₁ σ₁ * sandwichedQuasi α ρ₂ σ₂ := by
  rw [sandwichedQuasi_eq_direct, sandwichedQuasi_eq_direct,
    sandwichedQuasi_eq_direct]
  set β := (1 - α) / (2 * α)
  set P₁ := CFC.rpow σ₁ β
  set P₂ := CFC.rpow σ₂ β
  letI : ContinuousFunctionalCalculus ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) IsSelfAdjoint :=
    (fun (H : Type (max u₁ u₂)) [Qudit H] =>
      (inferInstance : ContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)
  letI : NonUnitalContinuousFunctionalCalculus ℝ (ℋ₁ ⊗[ℂ] ℋ₂ →ₗ[ℂ] ℋ₁ ⊗[ℂ] ℋ₂) IsSelfAdjoint :=
    (fun (H : Type (max u₁ u₂)) [Qudit H] =>
      (inferInstance : NonUnitalContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)
  letI : NonnegSpectrumClass ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) :=
    (fun (H : Type (max u₁ u₂)) [Qudit H] =>
      (inferInstance : NonnegSpectrumClass ℝ (L H))) (ℋ₁ ⊗[ℂ] ℋ₂)
  erw [TensorCFC.rpow_tensorProduct σ₁ σ₂ β hσ₁ hσ₂]
  change Tr (CFC.rpow (TensorProduct.map P₁ P₂ * TensorProduct.map ρ₁ ρ₂ * TensorProduct.map P₁ P₂) α) = _
  rw [show TensorProduct.map P₁ P₂ * TensorProduct.map ρ₁ ρ₂ * TensorProduct.map P₁ P₂ =
      TensorProduct.map (P₁ * ρ₁ * P₁) (P₂ * ρ₂ * P₂) from by
        rw [← TensorProduct.map_mul, ← TensorProduct.map_mul]]
  erw [TensorCFC.rpow_tensorProduct (P₁ * ρ₁ * P₁) (P₂ * ρ₂ * P₂) α
      (conjugate_nonneg_of_nonneg hρ₁ CFC.rpow_nonneg)
      (conjugate_nonneg_of_nonneg hρ₂ CFC.rpow_nonneg)]
  exact LinearMap.trace_tensorProduct'
    (CFC.rpow (P₁ * ρ₁ * P₁) α) (CFC.rpow (P₂ * ρ₂ * P₂) α)
end SandwichedRenyiRelativeEntropy
