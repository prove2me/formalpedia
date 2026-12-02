-- Prove2me | solution 1 for QuantumChannel.hasKraus_of_amplificationPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:43.541541+00:00
-- url     : https://prove2.me/submissions/0cae62d3-e94e-4eb0-a9cc-45f0365709a8

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_e7.hex_cb.Thm_QuantumChannel_choiPositive_of_amplificationPositive
import Theorems.hex_be.hex_53.Thm_QuantumChannel_hasKraus_of_choiPositive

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
    AmplificationPositive Φ → HasKraus Φ := by
  classical
  let b := Module.Free.chooseBasis ℂ ℋ₁
  exact hasKraus_of_choiPositive b Φ ∘
    choiPositive_of_amplificationPositive b Φ
end QuantumChannel
