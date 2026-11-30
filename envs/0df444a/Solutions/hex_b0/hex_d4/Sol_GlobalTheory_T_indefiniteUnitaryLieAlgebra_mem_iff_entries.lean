-- Prove2me | solution 1 for GlobalTheory.T.indefiniteUnitaryLieAlgebra_mem_iff_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:34:20.971207+00:00
-- url     : https://prove2.me/submissions/659f3d07-9bf9-4aa1-9da2-7eab77362c61

import Mathlib
import Definitions.hex_88.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntries
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_82.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntriesStatement
import Theorems.hex_a7.hex_4a.Thm_GlobalTheory_pcLieEntry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℂ), inG ε Z ↔ ∀ a b, (starRingEnd ℂ) (Z a b) = -((if ε a then (1 : ℂ) else -1) * (if ε b then (1 : ℂ) else -1) * Z b a) := by
  first | exact @GlobalTheory.pcLieEntry | exact GlobalTheory.pcLieEntry | (intros; apply GlobalTheory.pcLieEntry <;> assumption)
end _root_.GlobalTheory.T
