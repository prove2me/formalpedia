-- Prove2me | solution 1 for QuantumChannel.hasStinespring_of_cp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:31.104147+00:00
-- url     : https://prove2.me/submissions/2a8548c6-9d1d-4e7c-89fe-131a121ec82c

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_cf.hex_2c.Thm_QuantumChannel_hasStinespring_of_hasKraus
import Theorems.hex_14.hex_c9.Thm_QuantumChannel_hasKraus_of_cp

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
    IsCompletelyPositive Φ → HasStinespring Φ :=
  hasStinespring_of_hasKraus Φ ∘
    hasKraus_of_cp b Φ
end QuantumChannel
