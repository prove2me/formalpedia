-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.supportOrderContribution_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:13.072667+00:00
-- url     : https://prove2.me/submissions/e6414d56-984a-40d9-8c48-90735bc3a358

import Mathlib
import Definitions.hex_f2.hex_c0.Def_BKAR_CubePartition_Support_Growth
import Definitions.hex_96.hex_dc.Def_BKAR_CubePartition_Support_Contribution
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
set_option maxHeartbeats 120000
theorem solution
    (data : ActiveTerminalBranchData (Forest.empty V))
    (I : ForestIndex V) (order : List (Edge V))
    (ρ : (Edge V → ℝ) → ℝ) :
    data.supportOrderContribution I order ρ =
      Finset.sum
        ((Forest.empty V).activeEdges.attach.filter
          (fun e => (data.growth e).support = I ∧
            data.growthOrder e = order))
        (fun e => (data.growth e).terminal.orderedContribution order ρ) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
