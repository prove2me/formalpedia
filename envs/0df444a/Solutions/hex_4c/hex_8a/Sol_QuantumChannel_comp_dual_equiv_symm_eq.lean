-- Prove2me | solution 1 for QuantumChannel.comp_dual_equiv_symm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:45:34.308156+00:00
-- url     : https://prove2.me/submissions/3ebe514f-12b2-4e6f-a941-a74ebd64dafb

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Theorems.hex_6d.hex_74.Thm_QuantumChannel_dual_symm_comm

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution (b : Module.Basis ι ℂ ℋ₂)
  (B : L ℋ₂) : B ∘ₗ
      (b.toDualEquiv.symm : Module.Dual ℂ ℋ₂ →ₗ[ℂ] ℋ₂)
    = ((Module.evalEquiv ℂ ℋ₂).symm :
        Module.Dual ℂ (Module.Dual ℂ ℋ₂) →ₗ[ℂ] ℋ₂) ∘ₗ
      ((l_transpose b B) ∘ₗ
        (b.toDualEquiv.symm : Module.Dual ℂ ℋ₂ →ₗ[ℂ] ℋ₂)).dualMap := by
  ext x
  dsimp only [l_transpose]
  apply (Module.evalEquiv ℂ ℋ₂).injective
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Module.evalEquiv_apply,
    LinearEquiv.apply_symm_apply]
  ext y
  simp only [Module.Dual.eval_apply, LinearMap.dualMap_apply',
    LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.apply_symm_apply]
  have hxy := dual_symm_comm b (y ∘ₗ B) x
  simpa using hxy
end QuantumChannel
