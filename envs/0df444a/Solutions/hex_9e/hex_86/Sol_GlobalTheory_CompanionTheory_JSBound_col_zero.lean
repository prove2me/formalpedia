-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.col_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:31.930296+00:00
-- url     : https://prove2.me/submissions/0c3f85d4-0e65-4152-adef-26894b361294

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_a5.hex_13.Thm_GlobalTheory_CompanionTheory_JSBound_cM_zero
import Theorems.hex_b6.hex_12.Thm_GlobalTheory_CompanionTheory_JSBound_col_coe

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
theorem _root_.solution (k : ℕ) : col n k (0 : Fin (k + 1) → F) = 1 := by
  apply Units.ext
  rw [col_coe, cM_zero, add_zero, Units.val_one]
end GlobalTheory.CompanionTheory.JSBound
