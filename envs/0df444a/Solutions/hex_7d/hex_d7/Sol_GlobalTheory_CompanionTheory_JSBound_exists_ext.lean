-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:00:14.07865+00:00
-- url     : https://prove2.me/submissions/e776ee5b-091e-4519-a72d-b29730d5a823

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_ee.hex_c7.Thm_GlobalTheory_CompanionTheory_JSBound_det_extM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution {k : ℕ} (hk : k + 1 < n) (t : GL (Fin (k + 1)) F) :
    ∃ g : GL (Fin n) F, (g : Matrix (Fin n) (Fin n) F) =
      extM n (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) := by
  have hdet : (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  have hdet' : (extM n (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F)).det ≠ 0 := by
    rw [det_extM hk.le]
    exact hdet
  exact ⟨Matrix.nonsingInvUnit (extM n (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (isUnit_iff_ne_zero.mpr hdet'), rfl⟩
end GlobalTheory.CompanionTheory.JSBound
