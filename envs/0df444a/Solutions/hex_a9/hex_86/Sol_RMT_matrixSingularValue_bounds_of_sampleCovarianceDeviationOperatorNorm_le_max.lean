-- Prove2me | solution 1 for RMT.matrixSingularValue_bounds_of_sampleCovarianceDeviationOperatorNorm_le_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:30.159485+00:00
-- url     : https://prove2.me/submissions/29301c33-d17a-4a72-8d0c-6e4224c2e894

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_ec.hex_a8.Thm_RMT_matrixSingularValue_nonneg
import Theorems.hex_25.hex_2b.Thm_RMT_matrixSingularValue_sq_bounds_of_sampleCovarianceDeviationOperatorNorm_le
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {m n k : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hdev : sampleCovarianceDeviationOperatorNorm A ≤
      max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2))
    (hk : k < n) :
    √(m : ℝ) - B ≤ matrixSingularValue A k ∧
      matrixSingularValue A k ≤ √(m : ℝ) + B := by
  let a : ℝ := √(m : ℝ)
  let s : ℝ := matrixSingularValue A k
  let ε : ℝ := B / a
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha_pos : 0 < a := by
    dsimp [a]
    exact sqrt_pos.mpr hmR_pos
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have ha_sq : a ^ 2 = (m : ℝ) := by
    dsimp [a]
    exact sq_sqrt hmR_pos.le
  have hε_nonneg : 0 ≤ ε := div_nonneg hB ha_nonneg
  have hsq_bounds :=
    matrixSingularValue_sq_bounds_of_sampleCovarianceDeviationOperatorNorm_le
      (m := m) (n := n) (k := k) hm A hdev hk
  have hsq_lower : (m : ℝ) * (1 - max ε (ε ^ 2)) ≤ s ^ 2 := by
    simpa [s, ε, a] using hsq_bounds.1
  have hsq_upper : s ^ 2 ≤ (m : ℝ) * (1 + max ε (ε ^ 2)) := by
    simpa [s, ε, a] using hsq_bounds.2
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact matrixSingularValue_nonneg A
  have hupper_sq : s ^ 2 ≤ (a + B) ^ 2 := by
    by_cases hBa : B ≤ a
    · have hε_le_one : ε ≤ 1 := by
        dsimp [ε]
        exact div_le_one_of_le₀ hBa ha_nonneg
      have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith [hε_nonneg, hε_le_one]
      have hmax : max ε (ε ^ 2) = ε := max_eq_left hε_sq_le
      have hmul : (m : ℝ) * max ε (ε ^ 2) ≤ (m : ℝ) * ε :=
        mul_le_mul_of_nonneg_left (by rw [hmax]) hmR_pos.le
      calc
        s ^ 2 ≤ (m : ℝ) * (1 + max ε (ε ^ 2)) := hsq_upper
        _ ≤ a ^ 2 * (1 + ε) := by
              rw [ha_sq]
              nlinarith
        _ = a ^ 2 + a * B := by
              dsimp [ε]
              field_simp [ha_pos.ne']
        _ ≤ (a + B) ^ 2 := by
              nlinarith [ha_nonneg, hB, sq_nonneg B]
    · have ha_le_B : a ≤ B := le_of_not_ge hBa
      have hε_ge_one : 1 ≤ ε := by
        dsimp [ε]
        exact (one_le_div ha_pos).mpr ha_le_B
      have hε_le_sq : ε ≤ ε ^ 2 := by nlinarith [hε_nonneg, hε_ge_one]
      have hmax : max ε (ε ^ 2) = ε ^ 2 := max_eq_right hε_le_sq
      calc
        s ^ 2 ≤ (m : ℝ) * (1 + max ε (ε ^ 2)) := hsq_upper
        _ ≤ a ^ 2 * (1 + ε ^ 2) := by
              rw [ha_sq, hmax]
        _ = a ^ 2 + B ^ 2 := by
              dsimp [ε]
              field_simp [ha_pos.ne']
        _ ≤ (a + B) ^ 2 := by
              nlinarith [ha_nonneg, hB]
  have hupper : s ≤ a + B :=
    le_of_sq_le_sq hupper_sq (add_nonneg ha_nonneg hB)
  have hlower : a - B ≤ s := by
    by_cases hBa : B ≤ a
    · have hε_le_one : ε ≤ 1 := by
        dsimp [ε]
        exact div_le_one_of_le₀ hBa ha_nonneg
      have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith [hε_nonneg, hε_le_one]
      have hmax : max ε (ε ^ 2) = ε := max_eq_left hε_sq_le
      have hlower_sq : (a - B) ^ 2 ≤ s ^ 2 := by
        calc
          (a - B) ^ 2 ≤ a ^ 2 * (1 - ε) := by
                dsimp [ε]
                field_simp [ha_pos.ne']
                nlinarith [hB, hBa, ha_nonneg]
          _ = (m : ℝ) * (1 - max ε (ε ^ 2)) := by
                rw [ha_sq, hmax]
          _ ≤ s ^ 2 := hsq_lower
      exact le_of_sq_le_sq hlower_sq hs_nonneg
    · have hle_zero : a - B ≤ 0 := by
        exact sub_nonpos.mpr (le_of_not_ge hBa)
      exact hle_zero.trans hs_nonneg
  exact ⟨by simpa [a, s] using hlower, by simpa [a, s] using hupper⟩
end RMT
