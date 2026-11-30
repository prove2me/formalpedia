-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.extM_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:35.545245+00:00
-- url     : https://prove2.me/submissions/c18296e2-aefc-4dd5-a1af-a345d085c523

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_17.hex_09.Thm_GlobalTheory_CompanionTheory_JSBound_extM_pos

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
theorem _root_.solution {k : ℕ} (hk : k + 1 ≤ n) (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    (extM n t).submatrix (Fin.castLE hk) (Fin.castLE hk) = t := by
  ext i j
  rw [Matrix.submatrix_apply, extM_pos t (i := Fin.castLE hk i) (j := Fin.castLE hk j) ⟨i.2, j.2⟩]
  rfl
end GlobalTheory.CompanionTheory.JSBound
