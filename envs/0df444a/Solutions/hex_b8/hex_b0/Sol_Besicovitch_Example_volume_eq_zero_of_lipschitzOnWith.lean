-- Prove2me | solution 1 for Besicovitch.Example.volume_eq_zero_of_lipschitzOnWith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:07.492627+00:00
-- url     : https://prove2.me/submissions/4fa80ba1-c575-49eb-9fc9-b8a0fbf5a06a

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_ef.hex_f4.Thm_Besicovitch_Example_volume_Icc_inter_iInter_avoid_eq_zero
public import Theorems.hex_e7.hex_1b.Thm_Besicovitch_Example_ae_eventually_mem_avoid
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ≥0} {A : Set ℝ} (hA : A ⊆ Icc 0 1)
    (hg : LipschitzOnWith L besicovitchFun A) : volume A = 0 := by
  have hae := ae_eventually_mem_avoid hg
  rw [ae_iff] at hae
  -- the points of `A` that do not eventually avoid the grids are null
  have h1 : volume ({x | ¬ ∀ᶠ n in atTop, x ∈ avoid (L : ℝ) n} ∩ A) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply A _).trans hae.le)
  -- the points of `A` that eventually avoid the grids are null by the main theorem
  have h2 : volume ({x | ∀ᶠ n in atTop, x ∈ avoid (L : ℝ) n} ∩ A) = 0 := by
    refine measure_mono_null ?_
      (measure_iUnion_null fun N ↦ volume_Icc_inter_iInter_avoid_eq_zero L L.coe_nonneg N)
    rintro x ⟨hx, hxA⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    exact mem_iUnion.mpr ⟨N, hA hxA, mem_iInter.mpr fun n ↦ hN (N + n) (Nat.le_add_right N n)⟩
  have hA' : A = {x | ¬ ∀ᶠ n in atTop, x ∈ avoid (L : ℝ) n} ∩ A ∪
      {x | ∀ᶠ n in atTop, x ∈ avoid (L : ℝ) n} ∩ A := by
    ext x; simp only [mem_union, mem_inter_iff, mem_setOf_eq]; tauto
  rw [hA']
  exact measure_union_null h1 h2
end Besicovitch.Example
