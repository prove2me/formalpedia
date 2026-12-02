-- Prove2me | solution 1 for Besicovitch.Example.cellLength_succ_le_geom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:33.663385+00:00
-- url     : https://prove2.me/submissions/ecd9ccce-6afa-4624-a854-b3f8e44ff2a3

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) : cellLength (n + 1) ≤ (1 / 2) ^ n := by
  unfold cellLength
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
end Besicovitch.Example
