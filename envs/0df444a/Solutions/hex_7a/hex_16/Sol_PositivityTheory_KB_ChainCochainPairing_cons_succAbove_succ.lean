-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.cons_succAbove_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:37.22247+00:00
-- url     : https://prove2.me/submissions/4884550c-4204-4c93-ad48-fe21d3e06a32

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution {n : ℕ} (v : Y) (x : Fin (n + 1) → Y) (i : Fin (n + 1)) :
    (fun j : Fin (n + 1) => (Fin.cons v x : Fin (n + 2) → Y) ((Fin.succ i).succAbove j)) =
      Fin.cons v fun j => x (i.succAbove j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.succ_succAbove_succ]
end PositivityTheory.KB.ChainCochainPairing
