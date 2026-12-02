-- Prove2me | solution 1 for Besicovitch.Example.monotone_cellHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:19.13442+00:00
-- url     : https://prove2.me/submissions/d08f39a3-9a34-4000-b4fa-dc2b8719e0c3

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_5e.hex_d5.Thm_Besicovitch_Example_cellHull_subset_succ

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (U : Set ℝ) : Monotone fun n ↦ cellHull n U :=
  monotone_nat_of_le_succ fun n ↦ cellHull_subset_succ n U
end Besicovitch.Example
