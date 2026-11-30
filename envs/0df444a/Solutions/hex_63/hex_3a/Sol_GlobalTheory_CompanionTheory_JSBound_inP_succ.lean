-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.inP_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:39.043536+00:00
-- url     : https://prove2.me/submissions/ddc093aa-9bc1-4aa5-ae39-54fd5be4abcf

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds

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
theorem _root_.solution {k : ℕ} {g : GL (Fin n) F} (h : inP k g) : inP (k + 1) g := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun i j hi => h1 i j (by omega), fun i j hj => h2 i j (by omega)⟩
end GlobalTheory.CompanionTheory.JSBound
