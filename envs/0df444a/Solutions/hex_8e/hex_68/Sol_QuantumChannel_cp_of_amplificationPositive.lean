-- Prove2me | solution 1 for QuantumChannel.cp_of_amplificationPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:29.350162+00:00
-- url     : https://prove2.me/submissions/3d28340c-5e6b-4f3a-bbc6-776b5d5e3f7d

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_e7.hex_cb.Thm_QuantumChannel_choiPositive_of_amplificationPositive
import Theorems.hex_db.hex_12.Thm_QuantumChannel_hasStinespring_of_choiPositive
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
    AmplificationPositive Φ → IsCompletelyPositive Φ :=
  cp_of_hasStinespring Φ ∘
    hasStinespring_of_choiPositive b Φ ∘
    choiPositive_of_amplificationPositive b Φ
end QuantumChannel
