-- Prove2me | solution 1 for P2M_PositivityTheory_KB_StokesSlices_sum_insertNth__846859507bd4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:04:36.281126+00:00
-- url     : https://prove2.me/submissions/d76ab1b2-b7b2-4cab-bfc6-98e4ce975064

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution {m : ℕ} (i : Fin (m + 1)) (x : ℝ) (s : Fin m → ℝ) :
    ∑ j, i.insertNth x s j = x + ∑ j, s j := by
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
end PositivityTheory.KB.StokesSlices
