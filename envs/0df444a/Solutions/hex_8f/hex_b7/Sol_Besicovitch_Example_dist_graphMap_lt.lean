-- Prove2me | solution 1 for Besicovitch.Example.dist_graphMap_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:00.302753+00:00
-- url     : https://prove2.me/submissions/af6064b0-35c6-4daa-971a-ac9df7452ab5

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
public import Theorems.hex_0a.hex_47.Thm_Besicovitch_Example_abs_besicovitchFun_sub_le
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_11.hex_60.Thm_Besicovitch_Example_dist_graphMap


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {θ r : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) {n : ℕ}
    (hn : 4 / ((n : ℝ) + 1) ≤ 1 - θ) (hrn : cellLength (n + 1) < r) {x y : ℝ}
    (hxy : cellIndex n x = cellIndex n y) (hd : |x - y| < θ * r) :
    dist (graphMap x) (graphMap y) < r := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hpos := cellLength_pos (n + 1)
  have h1 := abs_besicovitchFun_sub_le hxy
  have h2 : 4 * cellLength (n + 1) / (n + 1) < (1 - θ) * r := by
    calc 4 * cellLength (n + 1) / (n + 1) = 4 / ((n : ℝ) + 1) * cellLength (n + 1) := by ring
      _ ≤ (1 - θ) * cellLength (n + 1) := mul_le_mul_of_nonneg_right hn hpos.le
      _ < (1 - θ) * r := mul_lt_mul_of_pos_left hrn (by linarith)
  have ha : (x - y) ^ 2 < (θ * r) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hd (abs_nonneg _) two_ne_zero
  have hb : (besicovitchFun x - besicovitchFun y) ^ 2 < ((1 - θ) * r) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (h1.trans_lt h2) (abs_nonneg _) two_ne_zero
  rw [dist_graphMap, Real.sqrt_lt' hr]
  nlinarith [mul_pos (mul_pos hr hr) (mul_pos hθ0 (sub_pos.2 hθ1))]
end Besicovitch.Example
