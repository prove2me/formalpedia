-- Prove2me | solution 1 for QuantumChannel.stinespring_cstarMatrix_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:32.37548+00:00
-- url     : https://prove2.me/submissions/5a84d1ef-5042-4500-b157-298f0dc31d1b

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_0e.hex_8c.Thm_QuantumChannel_cp_traceOutRight
import Theorems.hex_e7.hex_fa.Thm_QuantumChannel_isCompletelyPositive_comp
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
import Theorems.hex_ad.hex_28.Thm_QuantumChannel_isCompletelyPositive_krausTerm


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
    {ℋ₃ : Type u} [Qudit ℋ₃]
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) (hΦ : StinespringRep Φ ℋ₃) :
    ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (L ℋ₁)),
      0 ≤ M → 0 ≤ M.map Φ := by
  obtain ⟨A, hA⟩ := hΦ
  let K : T ℋ₁ (ℋ₂ ⊗[ℂ] ℋ₃) := krausTerm A
  have hΦeq : Φ = (traceOutRight (ℋ₂ := ℋ₂) (ℋ₃ := ℋ₃)).comp K := by
    apply LinearMap.ext
    intro X
    rw [hA X]
    simp [K, krausTerm, LinearMap.comp_assoc]
  have hCP : IsCompletelyPositive
      Φ := by
    rw [hΦeq]
    exact isCompletelyPositive_comp K (traceOutRight (ℋ₂ := ℋ₂) (ℋ₃ := ℋ₃))
      (isCompletelyPositive_krausTerm A)
      (cp_traceOutRight (stdOrthonormalBasis ℂ ℋ₃))
  exact (isCompletelyPositive_iff_cstarMatrix_nonneg Φ).mp hCP
end QuantumChannel
