-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.det_diagU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:54:47.901888+00:00
-- url     : https://prove2.me/submissions/2b52639b-4c5c-46b0-9f63-add324654496

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution (δ : Fin n → Lˣ) : Matrix.GeneralLinearGroup.det (diagU δ) = ∏ j, δ j := by
  ext
  first
  | (rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_prod]
     exact Matrix.det_diagonal)
  | simp [GlobalTheory.CompanionTheory.Jp.Hgt.diagU, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_diagonal]
end GlobalTheory.CompanionTheory.Jp.Hgt
