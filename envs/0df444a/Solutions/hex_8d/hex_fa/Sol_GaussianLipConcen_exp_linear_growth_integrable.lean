-- Prove2me | solution 1 for GaussianLipConcen.exp_linear_growth_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:26:10.074407+00:00
-- url     : https://prove2.me/submissions/d3a0cdfe-2a08-4417-af74-1b8bbc4ccd29

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0} (t : ℝ) :
    Integrable (fun x : 𝔼 => exp (|t| * (|f 0| + L * Real.sqrt n + L * ‖x‖)))
      (stdGaussianE n) := by
  let a := |f 0| + L * Real.sqrt n
  let b := (L : ℝ)
  have h_rewrite : ∀ x : 𝔼, exp (|t| * (|f 0| + L * Real.sqrt n + L * ‖x‖)) =
      exp (|t| * a) * exp ((|t| * b) * ‖x‖) := by
    intro x
    rw [show |f 0| + L * Real.sqrt n + L * ‖x‖ = a + b * ‖x‖ from by ring]
    rw [mul_add, exp_add]
    ring_nf
  simp_rw [h_rewrite]
  apply Integrable.const_mul
  let c := |t| * b
  have hc_nonneg : 0 ≤ c := by positivity
  unfold stdGaussianE
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let eM := e.symm.toHomeomorph.toMeasurableEquiv
  have h_map_eq : Measure.map e.symm (stdGaussianPi n) =
                  Measure.map eM (stdGaussianPi n) := rfl
  rw [h_map_eq, integrable_map_equiv eM]
  have h_norm_bound : ∀ w : Fin n → ℝ, ‖e.symm w‖ ≤ Real.sqrt n * ‖w‖ := by
    intro w
    rw [EuclideanSpace.norm_eq]
    have h_sum : ∑ i, ‖w i‖^2 ≤ n * ‖w‖^2 := by
      have h_each : ∀ i, ‖w i‖^2 ≤ ‖w‖^2 := fun i => by
        have := norm_le_pi_norm w i
        exact sq_le_sq' (by linarith [norm_nonneg (w i)]) this
      calc ∑ i, ‖w i‖^2 ≤ ∑ _ : Fin n, ‖w‖^2 := Finset.sum_le_sum (fun i _ => h_each i)
        _ = n * ‖w‖^2 := by simp
    calc Real.sqrt (∑ i, ‖w i‖^2)
        ≤ Real.sqrt (n * ‖w‖^2) := Real.sqrt_le_sqrt h_sum
      _ = Real.sqrt n * Real.sqrt (‖w‖^2) := Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt n * |‖w‖| := by rw [Real.sqrt_sq_eq_abs]
      _ = Real.sqrt n * ‖w‖ := by rw [abs_of_nonneg (norm_nonneg _)]
  have h_norm_sum : ∀ w : Fin n → ℝ, ‖w‖ ≤ ∑ i, |w i| := by
    intro w
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (w i))]
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
  let d := c * Real.sqrt n
  have h_prod_int : Integrable (fun w : Fin n → ℝ => ∏ i : Fin n, exp (d * |w i|))
      (stdGaussianPi n) := by
    unfold stdGaussianPi
    have h_factor : ∀ i : Fin n, Integrable (fun y : ℝ => exp (d * |y|)) (gaussianReal 0 1) := by
      intro i
      have h1 : Integrable (fun x => exp (d * x)) (gaussianReal 0 1) :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := 1) d
      have h2 : Integrable (fun x => exp ((-d) * x)) (gaussianReal 0 1) :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-d)
      have h2' : Integrable (fun ω => exp (-d * ω)) (gaussianReal 0 1) := by
        convert h2 using 2
      exact integrable_exp_mul_abs h1 h2'
    have := Integrable.fintype_prod (f := fun _ : Fin n => fun y : ℝ => exp (d * |y|))
      (μ := fun _ => gaussianReal 0 1) h_factor
    convert this using 1
  apply h_prod_int.mono'
  · exact (continuous_exp.comp
      ((continuous_const.mul continuous_norm).comp e.symm.continuous)).aestronglyMeasurable
  · filter_upwards with w
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
    have h1 : c * ‖eM w‖ ≤ c * (Real.sqrt n * ‖w‖) := by
      apply mul_le_mul_of_nonneg_left _ hc_nonneg
      have : eM w = e.symm w := rfl
      rw [this]
      exact h_norm_bound w
    have h2 : c * (Real.sqrt n * ‖w‖) = d * ‖w‖ := by ring
    have h3 : d * ‖w‖ ≤ d * ∑ i, |w i| := by
      apply mul_le_mul_of_nonneg_left (h_norm_sum w)
      positivity
    have h4 : exp (d * ∑ i, |w i|) = ∏ i : Fin n, exp (d * |w i|) := by
      rw [mul_sum, exp_sum]
    have h_eq : |t| * b * ‖eM w‖ = c * ‖eM w‖ := by ring
    calc exp (|t| * b * ‖eM w‖) = exp (c * ‖eM w‖) := by rw [h_eq]
      _ ≤ exp (c * (Real.sqrt n * ‖w‖)) := exp_le_exp.mpr h1
      _ = exp (d * ‖w‖) := by rw [h2]
      _ ≤ exp (d * ∑ i, |w i|) := exp_le_exp.mpr h3
      _ = ∏ i : Fin n, exp (d * |w i|) := h4
end GaussianLipConcen
