-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.pt_eqA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:39:14.648322+00:00
-- url     : https://prove2.me/submissions/555d3c39-6841-4e18-b0f6-657bbfb3b0ec

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Theorems.hex_4d.hex_96.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_pt_eq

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
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (A : Fin (q + 1) → V ≃L[ℝ] V) (t : Fin q → ℝ) (y : Fin (q + 1) → V) :
    A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)) = ∑ j, bary t j • A j (y j) :=
  pt_eq t (fun j => A j (y j))
end PositivityTheory.KB.LocalOverlapAverage.SimpM
