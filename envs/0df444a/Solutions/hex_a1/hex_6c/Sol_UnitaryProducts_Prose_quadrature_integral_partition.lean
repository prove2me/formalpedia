-- Prove2me | solution 1 for UnitaryProducts.Prose.quadrature_integral_partition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:43.232677+00:00
-- url     : https://prove2.me/submissions/dbaaa5a2-6407-4b3e-87a7-a662c67eba4a

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {K : ℝ → 𝕄} (T : ℕ)
    (hi : IntervalIntegrable K volume 0 T) :
    (∑ j ∈ Finset.range T, ∫ u in (0 : ℝ)..1, K ((j : ℝ) + u)) =
      ∫ t in (0 : ℝ)..T, K t := by
  have hcell (j : ℕ) (hj : j < T) : IntervalIntegrable K volume (j : ℝ) (j + 1 : ℕ) := by
    apply hi.mono_set
    rw [uIcc_of_le (by exact_mod_cast Nat.le_succ j), uIcc_of_le (Nat.cast_nonneg T)]
    exact Icc_subset_Icc (Nat.cast_nonneg j) (by exact_mod_cast hj)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ)) hcell
  simpa only [intervalIntegral.integral_comp_add_left, add_zero, Nat.cast_zero,
    Nat.cast_add, Nat.cast_one] using hsum
end UnitaryProducts.Prose
