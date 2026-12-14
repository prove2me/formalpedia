-- Prove2me | solution 2 for BKAR.Forest.firstBoundarySupportOrderContribution_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:13.570673+00:00
-- url     : https://prove2.me/submissions/da2567b9-7dc4-41f2-a22b-10a820d8e0aa

import Mathlib
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Definitions.hex_20.hex_d4.Def_BKAR_OrderedAssembly_AllBranchesRegrouping
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 120000
theorem solution
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V) (order : List (Edge V))
    (ρ : (Edge V → ℝ) → ℝ) :
    firstBoundarySupportOrderContribution choices I order ρ =
      Finset.sum
        ((Forest.empty V).activeEdges.attach.filter
          (fun e =>
            (choices (Forest.empty V) e).forest.support = I ∧
              [e.val] = order))
        (fun e =>
          (choices (Forest.empty V) e).forest.orderedContribution order ρ) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
