-- Prove2me | solution 1 for QuantumChannel.cp_of_hasRankStinespring
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:52.42653+00:00
-- url     : https://prove2.me/submissions/b1b7adb7-95ce-4cbd-8143-db70215d60ac

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_a3.hex_27.Thm_QuantumChannel_hasStinespring_of_hasRankStinespring
import Theorems.hex_cf.hex_d1.Thm_QuantumChannel_cp_of_hasStinespring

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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    HasRankStinespring b Φ → IsCompletelyPositive Φ :=
  cp_of_hasStinespring Φ ∘
    hasStinespring_of_hasRankStinespring b Φ
end QuantumChannel
