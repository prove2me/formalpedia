-- Prove2me | solution 1 for QuantumChannel.hasKraus_of_choiPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:06.889153+00:00
-- url     : https://prove2.me/submissions/72fa0e5f-7ff6-42d8-9e5a-d887396be05d

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_9a.hex_b4.Thm_QuantumChannel_hasRankKraus_of_choiPositive
import Theorems.hex_00.hex_1b.Thm_QuantumChannel_hasKraus_of_hasRankKraus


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
    ChoiPositive b Φ → HasKraus Φ :=
  hasKraus_of_hasRankKraus b Φ ∘
    hasRankKraus_of_choiPositive b Φ
end QuantumChannel
