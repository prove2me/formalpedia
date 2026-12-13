-- Prove2me | solution 2 for BKAR.Forest.firstBoundarySupportContribution_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:35.111532+00:00
-- url     : https://prove2.me/submissions/f3d0944d-2e1d-4d49-9421-66a868c7e1b2

import Mathlib
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Definitions.hex_20.hex_d4.Def_BKAR_OrderedAssembly_AllBranchesRegrouping
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) :
    firstBoundarySupportContribution choices I ρ =
      Finset.sum
        ((Forest.empty V).activeEdges.attach.filter
          (fun e => (choices (Forest.empty V) e).forest.support = I))
        (fun e =>
          (choices (Forest.empty V) e).forest.orderedContribution [e.val] ρ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold firstBoundarySupportContribution; try unfold choices; try unfold Finset.sum; first | rfl | simp_all | ring | omega | grind | aesop)
