-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:24:21.479809+00:00
-- url     : https://prove2.me/submissions/cd08eedf-3a8e-46f0-a9c8-6cfc85d85c26

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM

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
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (t : Fin q → ℝ) (y : Fin (q + 1) → V) :
    y 0 + ∑ j, t j • (y j.succ - y 0) = ∑ j, bary t j • y j := by
  rw [Fin.sum_univ_succ]
  simp only [bary, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
  abel
end PositivityTheory.KB.LocalOverlapAverage.SimpM
