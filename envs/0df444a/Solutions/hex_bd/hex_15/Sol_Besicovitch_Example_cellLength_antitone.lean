-- Prove2me | solution 1 for Besicovitch.Example.cellLength_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:30.996407+00:00
-- url     : https://prove2.me/submissions/a268560c-9815-4fd8-a5f9-7df1f699a2d2

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_18.hex_15.Thm_Besicovitch_Example_cellLength_succ_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution : Antitone cellLength := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have := cellLength_succ_le n
  have := cellLength_pos n
  linarith
end Besicovitch.Example
