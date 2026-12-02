-- Prove2me | solution 1 for QuantumChannel.isPositiveMap_of_amplificationPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:25.025154+00:00
-- url     : https://prove2.me/submissions/6bc1b399-1fca-4dc6-9ea5-3943affc03f3

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_49.hex_29.Thm_QuantumChannel_hasKraus_of_amplificationPositive
import Theorems.hex_c4.hex_53.Thm_QuantumChannel_isPositiveMap_of_hasKraus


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
    (Φ : T ℋ₁ ℋ₂) :
    AmplificationPositive Φ → IsPositiveMap Φ :=
  isPositiveMap_of_hasKraus Φ ∘
    hasKraus_of_amplificationPositive Φ
end QuantumChannel
