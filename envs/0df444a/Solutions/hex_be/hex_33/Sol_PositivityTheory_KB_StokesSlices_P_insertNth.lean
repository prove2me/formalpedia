-- Prove2me | solution 1 for PositivityTheory.KB.StokesSlices.P_insertNth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:19:56.210133+00:00
-- url     : https://prove2.me/submissions/ca037759-a869-4727-b398-6e60f09730d5

import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution {q : ℕ} (y : Fin (q + 2) → V) (i : Fin (q + 1)) (x : ℝ) (s : Fin q → ℝ) :
    y 0 + ∑ j, (i.insertNth x s : Fin (q + 1) → ℝ) j • (y j.succ - y 0) =
      y 0 + x • (y i.succ - y 0) + ∑ j, s j • (y (i.succAbove j).succ - y 0) := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [add_assoc]
end PositivityTheory.KB.StokesSlices
