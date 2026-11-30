-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.lower_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:10:22.029169+00:00
-- url     : https://prove2.me/submissions/1c1813f3-2049-4f8e-a920-9cc5d4a1acc0

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
import Theorems.hex_b7.hex_46.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_tauM_inv_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix
open scoped NNReal
namespace GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
private theorem sum_Ix_eq_sum_inl_add_sum_inr {M : Type} [AddCommMonoid M] (f : GlobalTheory.CompanionTheory.Jp.Ix n → M) :
    ∑ x, f x = ∑ i, f (Sum.inl i) + ∑ i, f (Sum.inr i) := by
  first
  | exact Fintype.sum_sum_type f
  | exact (Fintype.sum_equiv (Equiv.refl _ : GlobalTheory.CompanionTheory.Jp.Ix n ≃ (Fin n ⊕ Fin n)) f f
      (fun _ => rfl)).trans (Fintype.sum_sum_type f)
section Lift
variable {O : Type} [CommRing O] [IsLocalRing O]
end Lift
section Field
variable {L : Type} [Field L]
end Field
section Main
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
end Main
end GlobalTheory.CompanionTheory.Jp.Hgt
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution (κ : GL (Ix n) O) (w : Lˣ) (j c : Fin n) :
    (inL κ * (tauM w)⁻¹).1 (Sum.inr j) (Sum.inr c) = algebraMap O L (dBlk κ j c) * ((w⁻¹ : Lˣ) : L) := by
  rw [Units.val_mul, GlobalTheory.CompanionTheory.Jp.Hgt.tauM_inv_val, Matrix.mul_apply, sum_Ix_eq_sum_inl_add_sum_inr]
  simp [Matrix.diagonal_apply, GlobalTheory.CompanionTheory.Jp.inL, GlobalTheory.CompanionTheory.Jp.dBlk, Matrix.toBlocks₂₂,
    Matrix.GeneralLinearGroup.map_apply]
end GlobalTheory.CompanionTheory.Jp.Hgt
