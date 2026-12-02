-- Prove2me | solution 1 for Besicovitch.Example.cellCount_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:32.538668+00:00
-- url     : https://prove2.me/submissions/d511021f-a148-4f52-af92-999918529c60

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (cellCount n a b : ℝ) ≤ (b - a) / cellLength n + 2 := by
  have hpos := cellLength_pos n
  have h1 := Int.floor_le (b / cellLength n)
  have h2 := Int.lt_floor_add_one (a / cellLength n)
  have hdiv : a / cellLength n ≤ b / cellLength n := by gcongr
  have hnn : 0 ≤ cellIndex n b - cellIndex n a + 1 := by
    have : cellIndex n a ≤ cellIndex n b := Int.floor_mono hdiv
    omega
  have hcast : (cellCount n a b : ℝ) = ((cellIndex n b - cellIndex n a + 1 : ℤ) : ℝ) := by
    rw [cellCount, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  unfold cellIndex
  push_cast
  rw [sub_div]
  linarith
end Besicovitch.Example
