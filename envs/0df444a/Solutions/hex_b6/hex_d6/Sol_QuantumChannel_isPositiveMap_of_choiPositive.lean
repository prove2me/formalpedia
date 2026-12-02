-- Prove2me | solution 1 for QuantumChannel.isPositiveMap_of_choiPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:58.710155+00:00
-- url     : https://prove2.me/submissions/0d9102da-5bd1-4024-9af3-14105c82cdec

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_9a.hex_b4.Thm_QuantumChannel_hasRankKraus_of_choiPositive
import Theorems.hex_a7.hex_a7.Thm_QuantumChannel_isPositiveMap_of_hasRankKraus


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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    ChoiPositive b Φ → IsPositiveMap Φ :=
  isPositiveMap_of_hasRankKraus b Φ ∘
    hasRankKraus_of_choiPositive b Φ
end QuantumChannel
