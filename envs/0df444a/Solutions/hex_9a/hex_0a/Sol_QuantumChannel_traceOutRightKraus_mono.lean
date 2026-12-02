-- Prove2me | solution 1 for QuantumChannel.traceOutRightKraus_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:54.023155+00:00
-- url     : https://prove2.me/submissions/f388cb3b-c30d-40e6-b649-6b36946abe48

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_28.hex_10.Thm_QuantumChannel_traceOutRight_le_traceOutRight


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
    (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) {X Y : L ℋ₁} (hXY : X ≤ Y) :
    krausSuperoperator A X ≤ krausSuperoperator A Y := by
  apply traceOutRight_le_traceOutRight
  exact conjugate_map_le_map
    (krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A) hXY
end QuantumChannel
