-- Prove2me | solution 1 for GlobalTheory.T.exists_isFolnerSequenceBessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:45:40.700608+00:00
-- url     : https://prove2.me/submissions/6e0275c0-d20f-419b-999c-9aa863fd6b62

import Mathlib
import Definitions.hex_ab.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_42.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBesselStatement
import Theorems.hex_ef.hex_2e.Thm_GlobalTheory_SgInf_FolnerSets_exists_isFolner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μS : Measure (Mt k r)), inWb k r z → 0 < Tz k r z → IsHaarOn (Sset k r z) μS → ∃ Om : ℕ → Set (Mt k r), IsFolner (Sset k r z) μS Om := by
  first | exact @GlobalTheory.SgInf.FolnerSets.exists_isFolner | exact GlobalTheory.SgInf.FolnerSets.exists_isFolner | (intros; apply GlobalTheory.SgInf.FolnerSets.exists_isFolner <;> assumption)
end _root_.GlobalTheory.T
