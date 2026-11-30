-- Prove2me | solution 1 for RMT.randomVector_bad_event_subset_quadratic_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:06.997151+00:00
-- url     : https://prove2.me/submissions/56b2ab75-01c9-42d7-9279-6f0ab82530df

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_5c.hex_b5.Thm_RMT_centeredQuadraticForm_one_eq_norm_sq_sub_nat
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) {t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ √(n : ℝ)) :
    {ω | ‖HansonWright.randomVector X ω‖ < √(n : ℝ) - t} ⊆
      {ω | √(n : ℝ) * t ≤
        |HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin n) (Fin n) ℝ) X ω|} := by
  intro ω hω
  let q : ℝ := ‖HansonWright.randomVector X ω‖
  let a : ℝ := √(n : ℝ)
  have hq_nonneg : 0 ≤ q := norm_nonneg _
  have ha_nonneg : 0 ≤ a := sqrt_nonneg _
  have hdiff_nonneg : 0 ≤ a - t := sub_nonneg.mpr ht_le
  have hq_sq_lt : q ^ 2 < (a - t) ^ 2 := by
    exact (sq_lt_sq₀ hq_nonneg hdiff_nonneg).mpr hω
  have ha_sq : a ^ 2 = (n : ℝ) := by
    exact sq_sqrt (Nat.cast_nonneg n)
  have hdev : a * t ≤ (n : ℝ) - q ^ 2 := by
    have hle : q ^ 2 ≤ (a - t) ^ 2 := le_of_lt hq_sq_lt
    nlinarith [ha_sq, ht_nonneg, ht_le]
  have hcenter :
      HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin n) (Fin n) ℝ) X ω =
        q ^ 2 - (n : ℝ) := by
    simpa [q] using centeredQuadraticForm_one_eq_norm_sq_sub_nat hX_sq_int hsecond ω
  have hnonpos : q ^ 2 - (n : ℝ) ≤ 0 := by
    nlinarith [hdev, mul_nonneg ha_nonneg ht_nonneg]
  change √(n : ℝ) * t ≤
    |HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin n) (Fin n) ℝ) X ω|
  rw [hcenter]
  rw [abs_of_nonpos hnonpos]
  linarith
end RMT
