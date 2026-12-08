-- Prove2me | solution 3 for BKAR.Forest.ActiveBranchData.singleton_growth_eq_singletonGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:48:22.361781+00:00
-- url     : https://prove2.me/submissions/01bdce94-a221-4dca-8a11-b00d57454f33

import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveBranchData
variable {F : Forest V}
theorem solution
    (extensions : ∀ e : {e // e ∈ F.activeEdges},
      ActiveExtension F e.val)
    (e : {e // e ∈ F.activeEdges}) :
    (singleton extensions).growth e = (extensions e).singletonGrowth := by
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
  | (try unfold singleton; try unfold extensions; try unfold growth; first | rfl | simp_all | ring | omega | grind | aesop)
