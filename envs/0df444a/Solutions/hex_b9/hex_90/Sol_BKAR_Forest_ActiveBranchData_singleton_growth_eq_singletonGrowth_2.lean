-- Prove2me | solution 2 for BKAR.Forest.ActiveBranchData.singleton_growth_eq_singletonGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:32:11.188483+00:00
-- url     : https://prove2.me/submissions/97a9eb43-67f0-4cde-9d9e-e4d79ecbb5ed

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
