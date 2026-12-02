-- Prove2me | solution 1 for Besicovitch.Example.gridPoint_eq_gridPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:07.046039+00:00
-- url     : https://prove2.me/submissions/88d338e6-c3c3-4aad-bac2-c85b67f0a5cb

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Theorems.hex_9b.hex_f9.Thm_Besicovitch_Example_cellLength_eq_mul


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n m : ℕ} (hnm : n ≤ m) (i : ℤ) :
    ∃ k : ℤ, gridPoint n i = gridPoint m k := by
  refine ⟨i * (2 ^ (m ^ 2 - n ^ 2) : ℕ), ?_⟩
  unfold gridPoint
  rw [cellLength_eq_mul hnm]
  push_cast
  ring
end Besicovitch.Example
