-- Prove2me | solution 1 for Besicovitch.Example.not_both_sides
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:21.954679+00:00
-- url     : https://prove2.me/submissions/d3364b7e-2498-4d39-954a-c43d9ab3f0ec

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Theorems.hex_ed.hex_91.Thm_Besicovitch_Example_margin_le_half
public import Theorems.hex_92.hex_d3.Thm_Besicovitch_Example_lipschitz_strip_lt
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_71.hex_9b.Thm_Besicovitch_Example_le_abs_besicovitchFun_sub
public import Theorems.hex_37.hex_ae.Thm_Besicovitch_Example_mem_cell_iff
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ≥0} {A : Set ℝ} (hg : LipschitzOnWith L besicovitchFun A)
    {n : ℕ} (hn : 1 ≤ n) (i : ℤ) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hx' : x ∈ Ioo (gridPoint n i - margin L n) (gridPoint n i))
    (hy' : y ∈ Ico (gridPoint n i) (gridPoint n i + margin L n)) : False := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hm := margin_le_half hL hn
  have hpos := cellLength_pos n
  -- `x` lies in cell `i - 1` and `y` in cell `i`
  have hcx : cellIndex n x = i - 1 := by
    rw [← mem_cell_iff, cell, mem_Ico]
    simp only [gridPoint, mem_Ioo] at hx'
    push_cast
    constructor <;> nlinarith
  have hcy : cellIndex n y = i := by
    rw [← mem_cell_iff, cell, mem_Ico]
    simp only [gridPoint, mem_Ico] at hy'
    constructor <;> nlinarith
  have hadj : cellIndex n y = cellIndex n x + 1 ∨ cellIndex n x = cellIndex n y + 1 :=
    Or.inl (by rw [hcx, hcy]; ring)
  have hjump := le_abs_besicovitchFun_sub hn hadj
  have hlip := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq] at hlip
  have hxy : |x - y| < 2 * margin L n := by
    simp only [gridPoint, mem_Ioo, mem_Ico] at hx' hy'
    rw [abs_lt]; constructor <;> linarith
  have := lipschitz_strip_lt hL hn
  have hL' : (L : ℝ) * |x - y| ≤ L * (2 * margin L n) := by gcongr
  linarith
end Besicovitch.Example
