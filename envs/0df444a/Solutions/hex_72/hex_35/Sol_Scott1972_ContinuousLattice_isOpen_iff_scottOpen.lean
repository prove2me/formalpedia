-- Prove2me | solution 1 for Scott1972.ContinuousLattice.isOpen_iff_scottOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T05:31:55.872816+00:00
-- url     : https://prove2.me/submissions/ce528ad7-1ced-412b-868e-fca40d58536c

import Definitions.hex_92.hex_e5.Def_Scott1972_ContinuousLattice_WayBelow
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Order.DirSupClosed
import Definitions.hex_25.hex_0d.Def_Scott1972_ContinuousLattice_Specialization
import Theorems.hex_86.hex_1c.Thm_Scott1972_ContinuousLattice_ScottOpen_iff_dirSupInacc

set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Topology Set
universe u
variable {X : Type*} {D : Type u} [TopologicalSpace X] [CompleteLattice D]
namespace Scott1972.ContinuousLattice
theorem _root_.solution {U : Set D} : @IsOpen D scottTopologicalSpace U ↔ ScottOpen U := by
  rw [ScottOpen_iff_dirSupInacc, scottTopologicalSpace]
  have hinst : @IsScott D univ _ (Topology.scott D univ) :=
    @IsScott.mk D univ _ (Topology.scott D univ) rfl
  simpa [dirSupInaccOn_univ] using
    @IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn D univ _ (Topology.scott D univ) U hinst
end Scott1972.ContinuousLattice
