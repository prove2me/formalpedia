-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.extM_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:27.46631+00:00
-- url     : https://prove2.me/submissions/ca1dd900-fdc5-4b28-ab66-a489b30f1c48

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_66.hex_0d.Thm_GlobalTheory_CompanionTheory_JSBound_extM_neg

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
theorem _root_.solution {k : ℕ} (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (i j : Fin n)
    (hi : k + 1 ≤ (i : ℕ)) : extM n t i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
  exact extM_neg t (fun h => by obtain ⟨h1, h2⟩ := h; omega)
end GlobalTheory.CompanionTheory.JSBound
