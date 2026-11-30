-- Prove2me | solution 1 for LeastSquares.integral_abs_sup_le_two_mul_integral_sup_of_starShaped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:48.554095+00:00
-- url     : https://prove2.me/submissions/98081434-b6fc-4a0b-b775-14fecff77e59

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_68.hex_bf.Thm_LeastSquares_stdGaussianPi_neg_symm
import Theorems.hex_ff.hex_61.Thm_LeastSquares_empiricalProcess_zero
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_2c.hex_d0.Thm_LeastSquares_empiricalProcess_neg_w
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (H : Set (X → ℝ)) (x : Fin n → X)
    (hH : IsStarShaped H)
    (hint_pos : Integrable (fun w => ⨆ g ∈ H, empiricalProcess n x g w) (stdGaussianPi n))
    (hint_neg : Integrable (fun w => ⨆ g ∈ H, -empiricalProcess n x g w) (stdGaussianPi n)) :
    ∫ w, ⨆ g ∈ H, |empiricalProcess n x g w| ∂(stdGaussianPi n) ≤
    2 * ∫ w, ⨆ g ∈ H, empiricalProcess n x g w ∂(stdGaussianPi n) := by
  let μ := stdGaussianPi n
  let Z := fun (g : X → ℝ) (w : Fin n → ℝ) => empiricalProcess n x g w
  have h0_mem : (0 : X → ℝ) ∈ H := hH.1
  have hZ0 : ∀ w, Z 0 w = 0 := fun w => empiricalProcess_zero n x w

  have h_nonneg_sup : ∀ (f : (X → ℝ) → ℝ), f 0 = 0 →
      (∀ hbdd : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), f g), 0 ≤ ⨆ g ∈ H, f g) := by
    intro f hf0 hbdd
    have : f 0 ≤ ⨆ g ∈ H, f g := by
      calc f 0 = ⨆ (_ : (0 : X → ℝ) ∈ H), f 0 := by simp [h0_mem]
        _ ≤ ⨆ g ∈ H, f g := le_ciSup hbdd 0
    linarith [hf0]

  have h_pointwise : ∀ w, ⨆ g ∈ H, |Z g w| ≤ (⨆ g ∈ H, Z g w) + (⨆ g ∈ H, -Z g w) := by
    intro w
    by_cases hbdd_abs : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), |Z g w|)
    case neg =>
      rw [Real.iSup_of_not_bddAbove hbdd_abs]
      apply add_nonneg
      · by_cases hbdd_pos : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), Z g w)
        · exact h_nonneg_sup (fun g => Z g w) (hZ0 w) hbdd_pos
        · rw [Real.iSup_of_not_bddAbove hbdd_pos]
      · by_cases hbdd_neg : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), -Z g w)
        · exact h_nonneg_sup (fun g => -Z g w) (by simp [hZ0 w]) hbdd_neg
        · rw [Real.iSup_of_not_bddAbove hbdd_neg]
    case pos =>
      have hbdd_pos : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), Z g w) := by
        obtain ⟨M, hM⟩ := hbdd_abs
        refine ⟨M, ?_⟩
        rintro _ ⟨g, rfl⟩
        by_cases hg : g ∈ H
        · simp only [ciSup_pos hg]
          have := hM ⟨g, rfl⟩
          simp only [ciSup_pos hg] at this
          exact (le_abs_self _).trans this
        · simp only [ciSup_neg hg, Real.sSup_empty]
          have := hM ⟨0, rfl⟩
          simp only [ciSup_pos h0_mem, abs_zero, hZ0] at this
          linarith
      have hbdd_neg : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), -Z g w) := by
        obtain ⟨M, hM⟩ := hbdd_abs
        refine ⟨M, ?_⟩
        rintro _ ⟨g, rfl⟩
        by_cases hg : g ∈ H
        · simp only [ciSup_pos hg]
          have := hM ⟨g, rfl⟩
          simp only [ciSup_pos hg] at this
          calc -Z g w ≤ |-Z g w| := le_abs_self _
            _ = |Z g w| := abs_neg _
            _ ≤ M := this
        · simp only [ciSup_neg hg, Real.sSup_empty]
          have := hM ⟨0, rfl⟩
          simp only [ciSup_pos h0_mem, abs_zero, hZ0] at this
          linarith

      have h_nonneg_pos : 0 ≤ ⨆ g ∈ H, Z g w := h_nonneg_sup (fun g => Z g w) (hZ0 w) hbdd_pos
      have h_nonneg_neg : 0 ≤ ⨆ g ∈ H, -Z g w := h_nonneg_sup (fun g => -Z g w) (by simp [hZ0 w]) hbdd_neg

      apply ciSup_le
      intro g
      by_cases hg : g ∈ H
      case neg =>
        simp only [ciSup_neg hg, Real.sSup_empty]
        exact add_nonneg h_nonneg_pos h_nonneg_neg
      case pos =>
        simp only [ciSup_pos hg]
        cases' abs_cases (Z g w) with h h
        · rw [h.1]
          have h1 : Z g w ≤ ⨆ h ∈ H, Z h w := by
            have : Z g w ≤ ⨆ (_ : g ∈ H), Z g w := by rw [ciSup_pos hg]
            exact le_ciSup_of_le hbdd_pos g this
          linarith
        · rw [h.1]
          have h1 : -Z g w ≤ ⨆ h ∈ H, -Z h w := by
            have : -Z g w ≤ ⨆ (_ : g ∈ H), -Z g w := by rw [ciSup_pos hg]
            exact le_ciSup_of_le hbdd_neg g this
          linarith

  calc ∫ w, ⨆ g ∈ H, |Z g w| ∂μ
      ≤ ∫ w, ((⨆ g ∈ H, Z g w) + (⨆ g ∈ H, -Z g w)) ∂μ := by
        apply integral_mono_of_nonneg
        · apply Filter.Eventually.of_forall
          intro w
          apply Real.iSup_nonneg
          intro g
          by_cases hg : g ∈ H
          · simp only [ciSup_pos hg]; exact abs_nonneg _
          · simp only [ciSup_neg hg, Real.sSup_empty]; exact le_refl 0
        · exact hint_pos.add hint_neg
        · exact Filter.Eventually.of_forall h_pointwise
    _ = ∫ w, (⨆ g ∈ H, Z g w) ∂μ + ∫ w, (⨆ g ∈ H, -Z g w) ∂μ := integral_add hint_pos hint_neg
    _ = ∫ w, (⨆ g ∈ H, Z g w) ∂μ + ∫ w, (⨆ g ∈ H, Z g w) ∂μ := by
        -- Gaussian symmetry: ∫ sup(-Z(w)) dμ = ∫ sup(Z(w)) dμ
        congr 1
        have h_neg_eq : ∀ g w, -Z g w = Z g (-w) := fun g w => by
          simp only [Z]; exact (empiricalProcess_neg_w n x g w).symm
        conv_lhs =>
          arg 2; ext w
          rw [show (⨆ g ∈ H, -Z g w) = (⨆ g ∈ H, Z g (-w)) by
            congr 1; ext g; congr 1; ext _; exact h_neg_eq g w]
        have h_map_eq : μ.map (fun w => -w) = μ := stdGaussianPi_neg_symm n
        have hmeas_neg : Measurable (fun w : Fin n → ℝ => -w) := measurable_neg
        have hf_aes : AEStronglyMeasurable (fun w => ⨆ g ∈ H, Z g w) μ :=
          hint_pos.aestronglyMeasurable
        have hf_aes' : AEStronglyMeasurable (fun w => ⨆ g ∈ H, Z g w) (μ.map (fun w => -w)) := by
          rw [h_map_eq]; exact hf_aes
        calc ∫ w, ⨆ g ∈ H, Z g (-w) ∂μ
            = ∫ w, ⨆ g ∈ H, Z g w ∂(μ.map (fun w => -w)) := by
              symm
              exact integral_map hmeas_neg.aemeasurable hf_aes'
          _ = ∫ w, ⨆ g ∈ H, Z g w ∂μ := by rw [h_map_eq]
    _ = 2 * ∫ w, (⨆ g ∈ H, Z g w) ∂μ := by ring
end LeastSquares
