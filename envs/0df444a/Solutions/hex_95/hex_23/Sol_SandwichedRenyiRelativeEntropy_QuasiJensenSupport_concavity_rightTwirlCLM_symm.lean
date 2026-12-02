-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.QuasiJensenSupport.concavity_rightTwirlCLM_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:35:35.895303+00:00
-- url     : https://prove2.me/submissions/1a61decb-640e-487b-80f2-e6fa626cced7

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
section
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
section RepresentationSupport
variable {ℋ : Type u} [Qudit ℋ]
end RepresentationSupport
namespace QuasiJensenSupport
section JointlyConvexNonneg
attribute [local irreducible] quasiVar
end JointlyConvexNonneg
section JointlyConcaveNonneg
attribute [local irreducible] sandwichedQuasi
end JointlyConcaveNonneg
attribute [local irreducible] sandwichedQuasi quasiVar
private lemma concavity_tensorMap_bridge
    {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] (A : L ℋ₁) (B : L ℋ₂) :
    (TensorProduct.map A B).toContinuousLinearMap =
      HaarUnitaryCLM.tensorMap
        A.toContinuousLinearMap B.toContinuousLinearMap := by
  apply ContinuousLinearMap.coe_injective
  rfl
section JensenHaarCore
end JensenHaarCore
end QuasiJensenSupport
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar
namespace SandwichedRenyiRelativeEntropy.QuasiJensenSupport
theorem _root_.solution
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env]
    (X : L (𝒦 ⊗[ℂ] ℋ_env)) (u : unitary (B ℋ_env)) :
    ((concavityRightTwirlCLM X.toContinuousLinearMap u :
        B (𝒦 ⊗[ℂ] ℋ_env)) : L (𝒦 ⊗[ℂ] ℋ_env)) =
      TensorProduct.map (LinearMap.id (M := 𝒦))
          (((concavityUnitaryEquiv (ℋ := ℋ_env)).symm u : unitary (L ℋ_env)) : L ℋ_env)
            * X *
        TensorProduct.map (LinearMap.id (M := 𝒦))
          (star (((concavityUnitaryEquiv (ℋ := ℋ_env)).symm u :
            unitary (L ℋ_env)) : L ℋ_env)) := by
  let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) (𝒦 ⊗[ℂ] ℋ_env)
  let uLM := (concavityUnitaryEquiv (ℋ := ℋ_env)).symm u
  have hu : (uLM : L ℋ_env).toContinuousLinearMap =
      (u : B ℋ_env) := by
    exact congrArg Subtype.val ((concavityUnitaryEquiv (ℋ := ℋ_env)).apply_symm_apply u)
  have hstar (A : L ℋ_env) :
      (star A).toContinuousLinearMap = star A.toContinuousLinearMap := by
    change (LinearMap.adjoint A).toContinuousLinearMap = star A.toContinuousLinearMap
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact LinearMap.adjoint_toContinuousLinearMap A
  rw [ContinuousLinearMap.toLinearMap_eq_iff_eq_toContinuousLinearMap]
  change concavityRightTwirlCLM X.toContinuousLinearMap u = e (_ * X * _)
  rw [map_mul, map_mul]
  rw [concavityRightTwirlCLM]
  change _ =
    (TensorProduct.map (LinearMap.id (M := 𝒦)) (uLM : L ℋ_env)).toContinuousLinearMap *
      X.toContinuousLinearMap *
      (TensorProduct.map (LinearMap.id (M := 𝒦))
        (star (uLM : L ℋ_env))).toContinuousLinearMap
  rw [
    concavity_tensorMap_bridge, concavity_tensorMap_bridge, hu, hstar, hu]
  rfl
end SandwichedRenyiRelativeEntropy.QuasiJensenSupport
