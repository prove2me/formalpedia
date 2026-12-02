-- Prove2me | solution 1 for QuantumChannel.isCompletelyPositive_krausTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:45.723426+00:00
-- url     : https://prove2.me/submissions/d7608367-e781-47b7-b2ce-30801f9ee447

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Theorems.hex_25.hex_b7.Thm_QuantumChannel_ampSuper_krausTerm_eq
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
import Theorems.hex_07.hex_7b.Thm_QuantumChannel_isKPositive_iff_isPositiveMap_ampSuper
import Theorems.hex_58.hex_0f.Thm_QuantumChannel_isPositiveMap_krausTerm


set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (V : ℋ₁ →ₗ[ℂ] ℋ₂) :
    IsCompletelyPositive (krausTerm V) := by
  refine (isCompletelyPositive_iff_cstarMatrix_nonneg (krausTerm V)).mpr ?_
  intro k M hM
  have hK : IsKPositive k (krausTerm V) := by
    exact (isKPositive_iff_isPositiveMap_ampSuper (k := k) (Φ := krausTerm V)).mpr <| by
      simpa [ampSuper_krausTerm_eq] using
        isPositiveMap_krausTerm (V := ampKrausFactor k V)
  exact hK M hM
end QuantumChannel
