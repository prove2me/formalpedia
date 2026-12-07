-- Prove2me | solution 2 for QuantumChannel.finrank_kraus_environment
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:00.215621+00:00
-- url     : https://prove2.me/submissions/05906638-6bbe-4615-9923-64880abdb3d1

import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
theorem solution
    {κ : Type u} [DecidableEq κ] [Fintype κ] :
    Module.finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
