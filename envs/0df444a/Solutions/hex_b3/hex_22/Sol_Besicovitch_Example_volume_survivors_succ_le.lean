-- Prove2me | solution 1 for Besicovitch.Example.volume_survivors_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:38.040158+00:00
-- url     : https://prove2.me/submissions/dfd0cdb7-e8b7-4c7c-86eb-721c6812ae8d

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_11.hex_71.Thm_Besicovitch_Example_volume_inter_avoid_succ_le
public import Theorems.hex_f2.hex_8a.Thm_Besicovitch_Example_survivors_subset_Icc
public import Theorems.hex_9a.hex_0a.Thm_Besicovitch_Example_ordConnected_survivors_inter_cell

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) (N n : ℕ) :
    (volume (survivors L N (n + 1))).toReal ≤
      (1 - 1 / (((N : ℝ) + n + 1) * (L + 1))) * (volume (survivors L N n)).toReal +
        4 * (1 / 2) ^ (n + 1) := by
  have h := volume_inter_avoid_succ_le hL (N + n) (survivors_subset_Icc L N n)
    (ordConnected_survivors_inter_cell L N n (N + n) le_rfl)
  push_cast at h
  have h5 : ((1 : ℝ) / 2) ^ (N + n + 1) ≤ (1 / 2) ^ (n + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  show (volume (survivors L N n ∩ avoid L (N + n + 1))).toReal ≤ _
  linarith
end Besicovitch.Example
