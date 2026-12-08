-- Prove2me | solution 3 for QuantumChannel.finrank_kraus_environment
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:24.054715+00:00
-- url     : https://prove2.me/submissions/d87b6dcf-ccf4-45f8-8a56-1d1c3fa79246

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
  | (try unfold Module.finrank; try unfold EuclideanSpace; try unfold Fintype.card; first | rfl | omega | ring | norm_num | simp_all | grind)
