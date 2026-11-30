-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.col_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:22.356149+00:00
-- url     : https://prove2.me/submissions/fb0657ef-a464-4568-a196-093a0e0031ea

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_CompanionTheory_JSBound_cM_apply_neg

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
theorem _root_.solution (k : ℕ) (x : Fin (k + 1) → F) {i j : Fin n} (hij : j < i) :
    (1 + cM n k x) i j = 0 := by
  have hij' : (j : ℕ) < i := hij
  rw [Matrix.add_apply, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)),
    cM_apply_neg k x (fun h => by obtain ⟨h1, h2⟩ := h; omega), add_zero]
end GlobalTheory.CompanionTheory.JSBound
