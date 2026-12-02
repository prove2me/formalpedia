-- Prove2me | solution 1 for QuantumChannel.dual_symm_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:44:58.234469+00:00
-- url     : https://prove2.me/submissions/74efd8b6-e3df-4a60-9f90-b18ae928b4ff

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Theorems.hex_7f.hex_d3.Thm_QuantumChannel_dual_comm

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
    (b : Module.Basis ι R M) (x y : Module.Dual R M) :
  x (b.toDualEquiv.symm y) = y (b.toDualEquiv.symm x) := by
  nth_rw 1 [(by simp : x = b.toDualEquiv (b.toDualEquiv.symm x))]
  nth_rw 2 [(by simp : y = b.toDualEquiv (b.toDualEquiv.symm y))]
  rw [b.toDualEquiv_apply]
  apply dual_comm
end QuantumChannel
