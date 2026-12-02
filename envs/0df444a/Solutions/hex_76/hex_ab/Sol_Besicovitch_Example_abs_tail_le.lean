-- Prove2me | solution 1 for Besicovitch.Example.abs_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:18.60084+00:00
-- url     : https://prove2.me/submissions/1e08cc45-f856-4a6b-9c6d-5dac8a777810

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_5c.hex_51.Thm_Besicovitch_Example_summable_jumpHeight
public import Theorems.hex_b0.hex_dd.Thm_Besicovitch_Example_tsum_jumpHeight_tail_le
public import Theorems.hex_e1.hex_ad.Thm_Besicovitch_Example_abs_squareWave_sub_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (x y : ℝ) :
    |∑' m : ℕ, (squareWave (n + 1 + m) x - squareWave (n + 1 + m) y)| ≤
      4 * cellLength (n + 1) / (n + 1) := by
  have hsum : Summable fun m : ℕ ↦ 2 * jumpHeight (n + 1 + m) :=
    (summable_jumpHeight n).mul_left 2
  have hle : ∀ m : ℕ, ‖squareWave (n + 1 + m) x - squareWave (n + 1 + m) y‖ ≤
      2 * jumpHeight (n + 1 + m) := fun m ↦ by
    rw [Real.norm_eq_abs]; exact abs_squareWave_sub_le _ x y
  have hnorm : Summable fun m : ℕ ↦ ‖squareWave (n + 1 + m) x - squareWave (n + 1 + m) y‖ :=
    Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) hle hsum
  have h1 := norm_tsum_le_tsum_norm hnorm
  have h2 : ∑' m : ℕ, ‖squareWave (n + 1 + m) x - squareWave (n + 1 + m) y‖ ≤
      ∑' m : ℕ, 2 * jumpHeight (n + 1 + m) := Summable.tsum_le_tsum hle hnorm hsum
  have h3 : ∑' m : ℕ, 2 * jumpHeight (n + 1 + m) ≤
      2 * (2 * cellLength (n + 1) / (n + 1)) := by
    rw [tsum_mul_left]; gcongr; exact tsum_jumpHeight_tail_le n
  simp only [Real.norm_eq_abs] at h1 h2
  calc |∑' m : ℕ, (squareWave (n + 1 + m) x - squareWave (n + 1 + m) y)|
      ≤ ∑' m : ℕ, |squareWave (n + 1 + m) x - squareWave (n + 1 + m) y| := h1
    _ ≤ ∑' m : ℕ, 2 * jumpHeight (n + 1 + m) := h2
    _ ≤ 2 * (2 * cellLength (n + 1) / (n + 1)) := h3
    _ = 4 * cellLength (n + 1) / (n + 1) := by ring
end Besicovitch.Example
