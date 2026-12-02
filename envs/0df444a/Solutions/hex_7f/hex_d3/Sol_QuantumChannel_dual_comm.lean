-- Prove2me | solution 1 for QuantumChannel.dual_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:39:23.642897+00:00
-- url     : https://prove2.me/submissions/ecd1fc70-7dc7-4fba-aa16-0e6a1fd46619

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic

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
theorem _root_.solution {R : Type*} [CommSemiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] [Module.Free R M]
    (b : Module.Basis ι R M) (x y : M) :
  (b.toDual x) y = (b.toDual y) x := by
  rw [←(Module.Basis.sum_equivFun b x)]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  congr
  ext i
  rw [map_smul, map_smul, LinearMap.smul_apply]
  congr 1
  rw [←(Module.Basis.sum_equivFun b y)]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  congr
  ext j
  rw [map_smul, map_smul, LinearMap.smul_apply]
  congr 1
  rw [b.toDual_apply, b.toDual_apply]
  congr 1
  exact Eq.propIntro (fun a ↦ id (Eq.symm a)) fun a ↦ id (Eq.symm a)
end QuantumChannel
