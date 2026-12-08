-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.singleton_branchData
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:53:56.905299+00:00
-- url     : https://prove2.me/submissions/1a4b94a9-4c25-4316-959c-93310eb8026d

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
theorem solution
    (extensions : ∀ e : {e // e ∈ F.activeEdges},
      ActiveExtension F e.val)
    (hterm : ∀ e : {e // e ∈ F.activeEdges},
      (extensions e).forest.activeEdges = ∅) :
    (singleton extensions hterm).branchData =
      ActiveBranchData.singleton extensions := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
