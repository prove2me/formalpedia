-- Prove2me | solution 1 for QuantumChannel.isPositive_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:01.442458+00:00
-- url     : https://prove2.me/submissions/88c7fb4d-c5c1-45d1-a69c-d4a8bdef13df

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge

set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace QuantumChannel
theorem _root_.solution {A : L ℋ} (hA : IsSelfAdjoint A) {B : L ℋ} (hB : B.IsPositive) :
    (A * B * A).IsPositive := by
  have hadj : LinearMap.adjoint A = A := by
    rw [← LinearMap.star_eq_adjoint]; exact hA.star_eq
  have h := hB.conj_adjoint A
  rw [hadj] at h
  exact h
end QuantumChannel
