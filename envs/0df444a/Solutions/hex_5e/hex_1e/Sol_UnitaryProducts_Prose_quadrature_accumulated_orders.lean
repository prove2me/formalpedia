-- Prove2me | solution 1 for UnitaryProducts.Prose.quadrature_accumulated_orders
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:38.884162+00:00
-- url     : https://prove2.me/submissions/d06e097e-421c-40e2-ac81-ca3390b9c077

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
theorem _root_.solution {T : ℕ} (hT : 0 < T)
    (E F : ℕ → 𝕄) {L C : ℝ}
    (hE : ∀ j < T, ‖E j‖ ≤ L / T)
    (hF : ∀ j < T, ‖F j‖ ≤ C / (T : ℝ) ^ 2) :
    ‖∑ j ∈ Finset.range T, E j‖ ≤ L ∧
    ‖∑ j ∈ Finset.range T, F j‖ ≤ C / T := by
  have htr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  constructor
  · calc
      ‖∑ j ∈ Finset.range T, E j‖ ≤ ∑ j ∈ Finset.range T, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range T, L / T :=
        Finset.sum_le_sum fun j hj ↦ hE j (Finset.mem_range.mp hj)
      _ = L := by simp; field_simp
  · calc
      ‖∑ j ∈ Finset.range T, F j‖ ≤ ∑ j ∈ Finset.range T, ‖F j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range T, C / (T : ℝ) ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ hF j (Finset.mem_range.mp hj)
      _ = C / T := by simp; field_simp
end UnitaryProducts.Prose
