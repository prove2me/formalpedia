-- Prove2me | solution 1 for QuantumChannel.isPositiveMap_traceOutRightKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:11.065819+00:00
-- url     : https://prove2.me/submissions/e1d3835a-757d-4bc9-b837-410fffb2791f

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_14.hex_af.Thm_QuantumChannel_traceOutRight_kraus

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
theorem _root_.solution
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) :
    IsPositiveMap (krausSuperoperator A) := by
  intro X hX
  change 0 ≤ traceOutRight ((((krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A).comp X).comp
    (LinearMap.adjoint (krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A))))
  rw [traceOutRight_kraus (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A X]
  exact Finset.sum_nonneg fun a _ =>
    isPositiveMap_conjugate (ℋ₁ := ℋ₁) (ℋ₃ := ℋ₂) (A a) X hX
end QuantumChannel
