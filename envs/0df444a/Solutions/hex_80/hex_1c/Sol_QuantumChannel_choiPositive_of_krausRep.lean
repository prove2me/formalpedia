-- Prove2me | solution 1 for QuantumChannel.choiPositive_of_krausRep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:01.538157+00:00
-- url     : https://prove2.me/submissions/df07f41d-0e56-44ba-afc4-9c3704beef07

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_7b.hex_43.Thm_QuantumChannel_choi_kraus_expansion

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
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    KrausRep Φ κ → ChoiPositive b Φ := by
  rintro ⟨A, hA⟩
  have hΦ :
      Φ = ∑ a : κ, krausTerm (A a) := by
    apply LinearMap.ext
    intro X
    simpa [krausTerm] using hA X
  rw [hΦ]
  rw [ChoiPositive, choi_kraus_expansion]
  exact Finset.sum_nonneg fun a _ =>
    outer_product_self_nonneg (vec b (A a))
end QuantumChannel
