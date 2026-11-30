-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.exists_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:19:47.557698+00:00
-- url     : https://prove2.me/submissions/dc956317-33d9-4fe1-9f55-74fdcabfaf9d

module
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs

set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise
open Erdos274
open Erdos274.Group Erdos274.Group.ExactCovering
variable {G ι : Type*} [Group G] [Fintype ι] (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution (x : G) : ∃ i, x ∈ P.reps i • (P.parts i : Set G) := by
  simpa [← Set.mem_iUnion] using P.covers ▸ Set.mem_univ x
end Erdos274.Group.ExactCovering
