-- Prove2me | solution 2 for QuantumChannel.ampPlainEquiv_apply_apply_ds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:35.389984+00:00
-- url     : https://prove2.me/submissions/95f1759b-a32c-4eaf-8d82-a0dbae24b024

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
theorem solution
    (k : ℕ) (ℋ : Type*) [Qudit ℋ]
    (f : L (DS k ℋ)) (i j : Fin k) (x : ℋ) :
    ampPlainEquiv k ℋ f i j x = dsProj k ℋ i (f (dsIncl k ℋ j x)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
