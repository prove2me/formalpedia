-- Prove2me | solution 1 for Besicovitch.Example.ordConnected_survivors_inter_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:57.434607+00:00
-- url     : https://prove2.me/submissions/8c1841b9-6289-4370-9849-37765276b4d4

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_c4.hex_ec.Thm_Besicovitch_Example_ordConnected_avoid_inter_cell


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (N : ℕ) (n : ℕ) :
    ∀ M : ℕ, N + n ≤ M → ∀ i : ℤ, (survivors L N n ∩ cell M i).OrdConnected := by
  induction n with
  | zero => intro M _ i; exact ordConnected_Icc.inter ordConnected_Ico
  | succ n ih =>
    intro M hM i
    show (survivors L N n ∩ avoid L (N + n + 1) ∩ cell M i).OrdConnected
    rw [inter_inter_distrib_right]
    exact (ih M (by omega) i).inter
      (ordConnected_avoid_inter_cell L (n := N + n + 1) (m := M) (by omega) i)
end Besicovitch.Example
