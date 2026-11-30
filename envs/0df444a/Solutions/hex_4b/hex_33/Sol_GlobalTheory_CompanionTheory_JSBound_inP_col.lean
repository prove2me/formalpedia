-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.inP_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:58.943456+00:00
-- url     : https://prove2.me/submissions/5fdeebba-6456-4fac-b025-6f0887449d75

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_CompanionTheory_JSBound_cM_apply_neg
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
theorem _root_.solution (k : ℕ) (x : Fin (k + 1) → F) : inP (k + 1) (col n k x) := by
  unfold inP
  rw [col_coe]
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [Matrix.add_apply, cM_apply_neg k x (fun h' => absurd h'.2 (by omega)), add_zero]
  · rw [Matrix.add_apply, cM_apply_neg k x (fun h' => absurd h'.1 (by omega)), add_zero]
end GlobalTheory.CompanionTheory.JSBound
