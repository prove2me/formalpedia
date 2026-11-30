-- Prove2me | solution 1 for SeveralComplexVariables.hasSum_multiIndex_cauchyKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:51.903054+00:00
-- url     : https://prove2.me/submissions/cc84918e-c4d3-4710-830b-36f82d6f16d3

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_4e.hex_a7.Thm_SeveralComplexVariables_hasSum_pi_geometric
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.count_multiIndexList
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {z c h : Fin d → ℂ}
    (hz : ∀ i, z i ≠ c i) (hh : ∀ i, ‖h i‖ < ‖z i - c i‖) :
    HasSum (fun m : Fin d → ℕ => (∏ i, h i ^ m i) * cauchyKernel m c z)
      (∏ i, (z i - (c + h) i)⁻¹) := by
  have hx : ∀ i, ‖h i / (z i - c i)‖ < 1 := by
    intro i
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)))]
    exact hh i
  have hs := (hasSum_pi_geometric (fun i => h i / (z i - c i)) hx).mul_right
    (∏ i, (z i - c i)⁻¹)
  have hterm (m : Fin d → ℕ) : (∏ i, h i ^ m i) * cauchyKernel m c z =
      (∏ i, (h i / (z i - c i)) ^ m i) * ∏ i, (z i - c i)⁻¹ := by
    rw [cauchyKernel, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [pow_succ, div_pow, inv_pow]
    field_simp [sub_ne_zero.mpr (hz i)]
  have hconst : (∏ i, (z i - (c + h) i)⁻¹) =
      (∏ i, (1 - h i / (z i - c i))⁻¹) * ∏ i, (z i - c i)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hzi : z i - c i ≠ 0 := sub_ne_zero.mpr (hz i)
    have hzih : z i - (c + h) i ≠ 0 := by
      intro heq
      have he : z i - c i = h i := by
        have H := sub_eq_zero.mp heq
        simp only [Pi.add_apply] at H
        linear_combination H
      exact (hh i).ne (congrArg norm he.symm)
    simp only [Pi.add_apply]
    field_simp [hzi, hzih]
    ring
  simpa only [hterm, hconst] using hs
end SeveralComplexVariables
