-- Prove2me | solution 1 for QuantumChannel.isPositiveMap_krausTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:45:20.381255+00:00
-- url     : https://prove2.me/submissions/e0f5d8a1-87ac-421f-82e1-d68c6c416957

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore

set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (V : ℋ₁ →ₗ[ℂ] ℋ₂) :
    IsPositiveMap (krausTerm V) := by
  intro A hA
  exact (LinearMap.nonneg_iff_isPositive _).2 <| by
    simpa [krausTerm, LinearMap.star_eq_adjoint] using
      ((LinearMap.nonneg_iff_isPositive A).1 hA).conj_adjoint V
end QuantumChannel
