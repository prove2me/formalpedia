-- Prove2me | solution 3 for QuantumChannel.ampPlainEquiv_apply_apply_ds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:04.017668+00:00
-- url     : https://prove2.me/submissions/7817c3b1-d1f9-47a8-8a20-d6316a4396f9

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ampPlainEquiv; try unfold dsProj; try unfold dsIncl; first | rfl | omega | ring | norm_num | simp_all | grind)
