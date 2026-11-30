-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Euler.weight_mean_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:50:55.679924+00:00
-- url     : https://prove2.me/submissions/9509923e-6450-4c8a-8e30-7025c1f2bc19

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler
import Theorems.hex_67.hex_89.Thm_OAI_GaussianPropeller_Translation_stdGaussian_map_add

open MeasureTheory ProbabilityTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler
open scoped ENNReal RealInnerProductSpace

namespace F3

lemma shift_lintegral {n : ℕ} (f : Vec n → ℝ≥0∞) (hf : Measurable f) (v : Vec n) :
    ∫⁻ x, f (x + v) ∂stdGaussian (Vec n) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2)) * f x ∂stdGaussian (Vec n) := by
  have h := OAI.GaussianPropeller.Translation.stdGaussian_map_add (ι := Fin n) v
  rw [← lintegral_map hf (by fun_prop), h, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

/-- Main real bound: ∫ w e^{⟪v,x⟫} ≤ exp(‖v‖²/2 + L‖v‖) ρ, with integrability. -/
lemma exp_moment {n : ℕ} (w : Vec n → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 < w x)
    (hw1 : ∀ x, w x ≤ 1) (L : ℝ)
    (hL : ∀ x y : Vec n, w (x + y) ≤ w x * Real.exp (L * ‖y‖)) (v : Vec n) :
    Integrable (fun x => w x * Real.exp ⟪v, x⟫) (stdGaussian (Vec n)) ∧
    ∫ x, w x * Real.exp ⟪v, x⟫ ∂stdGaussian (Vec n) ≤
      Real.exp (‖v‖ ^ 2 / 2 + L * ‖v‖) * ∫ x, w x ∂stdGaussian (Vec n) := by
  set γ := stdGaussian (Vec n)
  have hwi : Integrable w γ :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (hw0 x)]; exact hw1 x)
  have hmeas : Measurable (fun x => w x * Real.exp ⟪v, x⟫) := by fun_prop
  -- lintegral identity
  have hA : ∫⁻ x, ENNReal.ofReal (w x * Real.exp ⟪v, x⟫) ∂γ =
      ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / 2)) * ∫⁻ x, ENNReal.ofReal (w (x + v)) ∂γ := by
    rw [shift_lintegral (fun x => ENNReal.ofReal (w x)) (by fun_prop) v, ← lintegral_const_mul _ (by fun_prop)]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.exp_sub]; field_simp
  have hB : ∫⁻ x, ENNReal.ofReal (w (x + v)) ∂γ ≤
      ENNReal.ofReal (Real.exp (L * ‖v‖)) * ∫⁻ x, ENNReal.ofReal (w x) ∂γ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hL x v)
  have hρ : ∫⁻ x, ENNReal.ofReal (w x) ∂γ = ENNReal.ofReal (∫ x, w x ∂γ) :=
    (ofReal_integral_eq_lintegral_ofReal hwi (Filter.Eventually.of_forall fun x => (hw0 x).le)).symm
  have hC : ∫⁻ x, ENNReal.ofReal (w x * Real.exp ⟪v, x⟫) ∂γ ≤
      ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / 2 + L * ‖v‖) * ∫ x, w x ∂γ) := by
    rw [hA, Real.exp_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← hρ]
    exact mul_le_mul_right hB _
  have hpos : ∀ x, 0 ≤ w x * Real.exp ⟪v, x⟫ := fun x => by have := hw0 x; positivity
  have hint : Integrable (fun x => w x * Real.exp ⟪v, x⟫) γ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpos)]
    exact lt_of_le_of_lt hC ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have := (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hpos))
  rw [← this] at hC
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (integral_nonneg (μ := γ) (fun x => (hw0 x).le)))).1 hC

lemma one_side {n : ℕ} (w : Vec n → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 < w x)
    (hw1 : ∀ x, w x ≤ 1) (L : ℝ)
    (hL : ∀ x y : Vec n, w (x + y) ≤ w x * Real.exp (L * ‖y‖)) (v : Vec n) :
    (∫ g, w g * ⟪g, v⟫ ∂stdGaussian (Vec n)) / (∫ g, w g ∂stdGaussian (Vec n)) ≤
      ‖v‖ ^ 2 / 2 + L * ‖v‖ := by
  set γ := stdGaussian (Vec n)
  obtain ⟨hint, hle⟩ := exp_moment w hw hw0 hw1 L hL v
  have hwi : Integrable w γ :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (hw0 x)]; exact hw1 x)
  have hρpos : 0 < ∫ x, w x ∂γ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hw0 x).le) hwi]
    have : Function.support w = Set.univ := Set.eq_univ_of_forall fun x => (hw0 x).ne'
    rw [this]; simp
  have hXi : Integrable (fun x : Vec n => ⟪x, v⟫) γ :=
    ((innerSL ℝ v).integrable_comp IsGaussian.integrable_id).congr
      (Filter.Eventually.of_forall fun x => by simp [real_inner_comm])
  have hwX : Integrable (fun x => w x * ⟪x, v⟫) γ := by
    refine hXi.bdd_mul (c := 1) hw.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hw0 x)]; exact hw1 x
  set ρ := ∫ x, w x ∂γ
  set m := (∫ g, w g * ⟪g, v⟫ ∂γ) / ρ
  have hmρ : ∫ g, w g * ⟪g, v⟫ ∂γ = m * ρ := by simp only [m]; field_simp
  -- Jensen
  have hJ : Real.exp m * ρ ≤ ∫ x, w x * Real.exp ⟪v, x⟫ ∂γ := by
    have hpt : ∀ x, w x * (Real.exp m * (⟪x, v⟫ - m + 1)) ≤ w x * Real.exp ⟪v, x⟫ := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (hw0 x).le
      have := Real.add_one_le_exp (⟪x, v⟫ - m)
      calc Real.exp m * (⟪x, v⟫ - m + 1) ≤ Real.exp m * Real.exp (⟪x, v⟫ - m) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = Real.exp ⟪v, x⟫ := by rw [← Real.exp_add, real_inner_comm]; ring_nf
    have hlhs : ∫ x, w x * (Real.exp m * (⟪x, v⟫ - m + 1)) ∂γ = Real.exp m * ρ := by
      have : (fun x => w x * (Real.exp m * (⟪x, v⟫ - m + 1))) =
          fun x => Real.exp m * (w x * ⟪x, v⟫) + Real.exp m * (1 - m) * w x := by
        funext x; ring
      rw [this, integral_add (hwX.const_mul _) (hwi.const_mul _), integral_const_mul,
        integral_const_mul, hmρ]
      ring
    rw [← hlhs]
    exact integral_mono ((hwX.const_mul (Real.exp m)).add (hwi.const_mul (Real.exp m * (1 - m)))
      |>.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)) hint hpt
  have h2 : Real.exp m ≤ Real.exp (‖v‖ ^ 2 / 2 + L * ‖v‖) :=
    le_of_mul_le_mul_right (hJ.trans hle) hρpos
  exact Real.exp_le_exp.1 h2

end F3

theorem solution {n : ℕ} (w : Vec n → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 < w x) (hw1 : ∀ x, w x ≤ 1) (L : ℝ)
    (hL : ∀ x y : Vec n, w (x + y) ≤ w x * Real.exp (L * ‖y‖)) (u : Vec n) :
    |(∫ g, w g * inner ℝ g u ∂gaussian n) / (∫ g, w g ∂gaussian n)| ≤
      ‖u‖ ^ 2 / 2 + L * ‖u‖ := by
  unfold gaussian
  rw [abs_le]
  constructor
  · have h := F3.one_side w hw hw0 hw1 L hL (-u)
    simp only [inner_neg_right, mul_neg, integral_neg, neg_div, norm_neg] at h
    linarith
  · exact F3.one_side w hw hw0 hw1 L hL u
