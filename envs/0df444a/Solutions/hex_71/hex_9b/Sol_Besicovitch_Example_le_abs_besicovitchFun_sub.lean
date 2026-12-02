-- Prove2me | solution 1 for Besicovitch.Example.le_abs_besicovitchFun_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:32.80144+00:00
-- url     : https://prove2.me/submissions/2dd816bd-78f5-4c7d-9087-f309fd197992

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_18.hex_15.Thm_Besicovitch_Example_cellLength_succ_le
public import Theorems.hex_93.hex_76.Thm_Besicovitch_Example_cellLength_succ_le_of_pos
public import Theorems.hex_bd.hex_15.Thm_Besicovitch_Example_cellLength_antitone
public import Theorems.hex_b8.hex_ad.Thm_Besicovitch_Example_abs_squareWave
public import Theorems.hex_07.hex_40.Thm_Besicovitch_Example_squareWave_eq_of_cellIndex_eq
public import Theorems.hex_c5.hex_4c.Thm_Besicovitch_Example_squareWave_add_squareWave_of_adjacent
public import Theorems.hex_a1.hex_9f.Thm_Besicovitch_Example_cellIndex_sub_le
public import Theorems.hex_ef.hex_19.Thm_Besicovitch_Example_besicovitchFun_sub_eq
public import Theorems.hex_76.hex_ab.Thm_Besicovitch_Example_abs_tail_le
public import Theorems.hex_9d.hex_dd.Thm_Besicovitch_Example_abs_sub_lt_of_adjacent

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (h : cellIndex n y = cellIndex n x + 1 ∨ cellIndex n x = cellIndex n y + 1) :
    cellLength n / n ≤ |besicovitchFun x - besicovitchFun y| := by
  have hne : cellIndex n x ≠ cellIndex n y := by rcases h with h | h <;> omega
  -- the least level `k ≥ 1` at which `x` and `y` separate
  classical
  have hex : ∃ k, 1 ≤ k ∧ cellIndex k x ≠ cellIndex k y := ⟨n, hn, hne⟩
  obtain ⟨k, hk1, hkne, hkn, hmin⟩ :
      ∃ k, 1 ≤ k ∧ cellIndex k x ≠ cellIndex k y ∧ k ≤ n ∧
      ∀ j, 1 ≤ j → j < k → cellIndex j x = cellIndex j y :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, Nat.find_min' hex ⟨hn, hne⟩,
      fun j hj hjk ↦ by_contra fun hc ↦ Nat.find_min hex hjk ⟨hj, hc⟩⟩
  -- `x` and `y` are adjacent at level `k`
  have hadj : cellIndex k y = cellIndex k x + 1 ∨ cellIndex k x = cellIndex k y + 1 := by
    rcases hkn.lt_or_eq with hlt | heq
    · have hdist : |x - y| < cellLength k :=
        calc |x - y| < 2 * cellLength n := abs_sub_lt_of_adjacent h
          _ ≤ 2 * cellLength (k + 1) := by gcongr; exact cellLength_antitone hlt
          _ ≤ cellLength k := by linarith [cellLength_succ_le k]
      have := cellIndex_sub_le hdist
      rw [abs_le] at this
      omega
    · rw [heq]; exact h
  -- split off the levels below `k`, which cancel, and level `k` itself
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsplit := besicovitchFun_sub_eq (k' + 1) x y
  rw [sum_range_succ] at hsplit
  have hlow : ∑ m ∈ range k', (squareWave (m + 1) x - squareWave (m + 1) y) = 0 := by
    refine sum_eq_zero fun m hm ↦ ?_
    rw [squareWave_eq_of_cellIndex_eq (hmin (m + 1) (by omega) (by simpa using hm)), sub_self]
  rw [hlow, zero_add] at hsplit
  have hlevel : squareWave (k' + 1) x - squareWave (k' + 1) y = 2 * squareWave (k' + 1) x := by
    have := squareWave_add_squareWave_of_adjacent hadj; linarith
  set T := ∑' m : ℕ, (squareWave (k' + 1 + 1 + m) x - squareWave (k' + 1 + 1 + m) y) with hT
  have htail := abs_tail_le (k' + 1) x y
  rw [← hT] at htail
  push_cast at htail
  -- numerics, with `K = k' + 1 ≥ 1`
  have hK : (1 : ℝ) ≤ (k' : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k']
  have hKpos : (0 : ℝ) < (k' : ℝ) + 1 := by linarith
  have hratio := cellLength_succ_le_of_pos hk1
  have hpos := cellLength_pos (k' + 1)
  have hpos' := cellLength_pos (k' + 1 + 1)
  have hT' : 4 * cellLength (k' + 1 + 1) / ((k' : ℝ) + 1 + 1) ≤
      cellLength (k' + 1) / (2 * ((k' : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hjump : jumpHeight (k' + 1) = cellLength (k' + 1) / ((k' : ℝ) + 1) := by
    rw [jumpHeight, Nat.cast_add, Nat.cast_one]
  have hA : 0 ≤ cellLength (k' + 1) / ((k' : ℝ) + 1) := div_nonneg hpos.le hKpos.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn' : (k' : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hcl : cellLength n ≤ cellLength (k' + 1) := cellLength_antitone hkn
  calc cellLength n / n ≤ cellLength (k' + 1) / n := div_le_div_of_nonneg_right hcl hn'.le
    _ ≤ cellLength (k' + 1) / ((k' : ℝ) + 1) :=
        div_le_div_of_nonneg_left hpos.le hKpos hkn'
    _ ≤ 2 * jumpHeight (k' + 1) - |T| := by
        rw [hjump]
        have : cellLength (k' + 1) / (2 * ((k' : ℝ) + 1)) =
            cellLength (k' + 1) / ((k' : ℝ) + 1) / 2 := by rw [div_div, mul_comm]
        linarith
    _ = |2 * squareWave (k' + 1) x| - |-T| := by rw [abs_mul, abs_two, abs_squareWave, abs_neg]
    _ ≤ |2 * squareWave (k' + 1) x - -T| := abs_sub_abs_le_abs_sub _ _
    _ = |besicovitchFun x - besicovitchFun y| := by rw [sub_neg_eq_add, hsplit, hlevel]
end Besicovitch.Example
