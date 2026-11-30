-- Prove2me | solution 1 for GlobalTheory.T.pairSeqVerticalCycle_is_boundary_of_slices_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:31:33.814848+00:00
-- url     : https://prove2.me/submissions/676fe568-8059-40af-8e1d-1a3055a302b5

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_1b.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqVerticalCycleIsBoundaryOfSlicesExact
import Theorems.hex_ed.hex_e9.Thm_GlobalTheory_SeqCx_vertical_exact_of_columns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory.SeqCx
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V W : Type) (D : Set (List V × List W)) (a b : ℕ), (∀ l : List V, l.length = a → (∃ w, (l, w) ∈ D) → ExactAt {w | (l, w) ∈ D} b) → ∀ x ∈ chains2 D a b, vbd V W x = 0 → ∃ y ∈ chains2 D a (b + 1), vbd V W y = x := by
  first
  | exact @GlobalTheory.SeqCx.vertical_exact_of_columns
end _root_.GlobalTheory.T
