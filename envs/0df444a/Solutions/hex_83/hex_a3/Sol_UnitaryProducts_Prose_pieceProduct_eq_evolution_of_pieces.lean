-- Prove2me | solution 1 for UnitaryProducts.Prose.pieceProduct_eq_evolution_of_pieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:56.585155+00:00
-- url     : https://prove2.me/submissions/6c84d43c-e1af-47dd-b3db-69972de22be5

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_60.hex_0e.Thm_UnitaryProducts_Paper_piecewise_product_error_le_integral
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_06.hex_80.Thm_UnitaryProducts_Paper_regulated_evolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {K : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hK : ∀ x ∈ Icc 0 T, (K x).IsHermitian) (n : ℕ) (t : ℕ → ℝ)
    (ht : Monotone t ∧ t 0 = 0 ∧ t n = T) (G : ℕ → 𝕄)
    (hG : ∀ j < n, (G j).IsHermitian)
    (hpieces : ∀ j < n, ∀ x ∈ Ioo (t j) (t (j + 1)), K x = G j) :
    ∃ U : ℝ → 𝕄, Paper.IsEvolution K U 0 T ∧
      pieceProduct (scheduleDuration t n) G n = U T := by
  have hr : Paper.IsRegulated K 0 T := by
    simpa only [ht.2.1, ht.2.2] using Paper.piecewise_regulated K t G n hpieces
  obtain ⟨U, hU, _⟩ := Paper.regulated_evolution hT hK hr
  refine ⟨U, hU, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))⟩
  have hb := Paper.piecewise_product_error_le_integral hT hr hU n t ht G hG
  have hi : ∀ j < n, (∫ x in t j..t (j + 1), ‖K x - G j‖) = 0 := by
    intro j hj
    calc _ = ∫ _x in t j..t (j + 1), (0 : ℝ) := by
           apply intervalIntegral.integral_congr_ae
           have hn : ∀ᵐ x : ℝ ∂volume, x ≠ t (j + 1) := ae_iff.mpr (by simp)
           filter_upwards [hn] with x hx hmem
           rw [uIoc_of_le (ht.1 (Nat.le_succ j))] at hmem
           rw [hpieces j hj x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩, sub_self, norm_zero]
         _ = 0 := intervalIntegral.integral_zero
  simpa only [Finset.sum_eq_zero (fun j hj ↦ hi j (Finset.mem_range.mp hj))] using hb
end UnitaryProducts.Prose
