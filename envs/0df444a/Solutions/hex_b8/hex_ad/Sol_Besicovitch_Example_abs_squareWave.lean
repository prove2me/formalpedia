-- Prove2me | solution 1 for Besicovitch.Example.abs_squareWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:15.825599+00:00
-- url     : https://prove2.me/submissions/44d454c2-a947-4b1c-a13d-0ab12bd99b93

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_26.hex_f3.Thm_Besicovitch_Example_jumpHeight_nonneg

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (x : ℝ) : |squareWave n x| = jumpHeight n := by
  unfold squareWave
  split_ifs
  · rw [abs_neg, abs_of_nonneg (jumpHeight_nonneg n)]
  · rw [abs_of_nonneg (jumpHeight_nonneg n)]
end Besicovitch.Example
