-- Prove2me | solution 1 for Besicovitch.Example.lipschitz_strip_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:55.740478+00:00
-- url     : https://prove2.me/submissions/a29dddb1-24eb-475b-b288-2cceb10ed391

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    L * (2 * margin L n) < cellLength n / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos := cellLength_pos n
  have hL1 : (0 : ℝ) < L + 1 := by linarith
  have h : L * (2 * margin L n) = cellLength n / n * (L / (L + 1)) := by
    unfold margin; field_simp
  rw [h]
  have : L / (L + 1) < 1 := (div_lt_one hL1).mpr (by linarith)
  exact mul_lt_of_lt_one_right (by positivity) this
end Besicovitch.Example
