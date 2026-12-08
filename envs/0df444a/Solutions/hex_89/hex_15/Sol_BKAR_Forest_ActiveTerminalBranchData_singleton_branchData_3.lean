-- Prove2me | solution 3 for BKAR.Forest.ActiveTerminalBranchData.singleton_branchData
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:01:18.026253+00:00
-- url     : https://prove2.me/submissions/278ae101-b576-469c-8d16-a620bdff8d00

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
  | (try unfold singleton; try unfold extensions; try unfold branchData; first | rfl | simp_all | ring | omega | grind | aesop)
