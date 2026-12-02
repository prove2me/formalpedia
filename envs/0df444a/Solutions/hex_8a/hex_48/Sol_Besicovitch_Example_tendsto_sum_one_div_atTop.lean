-- Prove2me | solution 1 for Besicovitch.Example.tendsto_sum_one_div_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:03.600264+00:00
-- url     : https://prove2.me/submissions/0b3b24a9-3bc4-47d1-aba0-fbeb512e0942

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, 1 / (((N : ℝ) + k) * (L + 1))) atTop atTop := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0 : ℝ) < 1 / (((N : ℝ) + 1) * (L + 1)) := by positivity
  have hterm : ∀ k : ℕ, 1 / (((N : ℝ) + 1) * (L + 1)) * (1 / ((k : ℝ) + 1)) ≤
      1 / (((N : ℝ) + k) * (L + 1)) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hk) hL]
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (Tendsto.const_mul_atTop hc Real.tendsto_sum_range_one_div_nat_succ_atTop)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hterm k
end Besicovitch.Example
