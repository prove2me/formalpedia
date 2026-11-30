-- Prove2me | solution 1 for SmallBallProbability.small_ball_prob
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:28.096009+00:00
-- url     : https://prove2.me/submissions/6c1dfcaf-9748-45b3-8be1-18556b48e304

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb
import Theorems.hex_ee.hex_b1.Thm_SmallBallProbability_mgf_neg_le_inv_of_pdf_bounded
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private lemma integrable_exp_neg_mul_of_nonneg {X : Ω → ℝ}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X ω) (t : ℝ) (ht : 0 < t) :
    Integrable (fun ω => exp (-t * X ω)) μ := by
  refine Integrable.mono' (integrable_const 1) ?_ ?_
  · exact (measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable
  · filter_upwards [hX_nn] with ω hω
    simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt ht)) hω)
end SmallBallProbability
end

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
open SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace SmallBallProbability
theorem _root_.solution {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ)
    [hμ : IsProbabilityMeasure μ]
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ X i ω)
    (hX_pdf : ∀ i, HasPDF (X i) μ volume)
    (hX_pdf_le : ∀ i, ∀ᵐ x ∂volume, pdf (X i) μ volume x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : N = Fintype.card ι) :
    (μ {ω : Ω | (∑ i : ι, X i ω) ≤ ε * N}).toReal ≤ ((Real.exp 1 * ε : ℝ) ^ N : ℝ) := by
  -- Parameter definitions
  have ht : 0 < ε⁻¹ := inv_pos.mpr hε
  -- Integrability of exp(-t * Xᵢ) for each i
  have h_int_each (i : ι) : Integrable (fun ω => exp (-ε⁻¹ * X i ω)) μ :=
    integrable_exp_neg_mul_of_nonneg (hX_meas i) (hX_nn i) ε⁻¹ ht
  -- Integrability of exp(-t * ∑ Xᵢ)
  have h_int : Integrable (fun ω => exp (-ε⁻¹ * ∑ i, X i ω)) μ := by
    have := iIndepFun.integrable_exp_mul_sum (t := -ε⁻¹) (s := Finset.univ) hX_indep hX_meas
      (fun i _ => h_int_each i)
    simp only [Finset.sum_apply] at this
    exact this
  -- Apply Markov bound
  have h_markov := measure_le_le_exp_mul_mgf (X := fun ω => ∑ i, X i ω)
    (ε := ε * N) (t := -ε⁻¹) (by linarith : -ε⁻¹ ≤ 0) h_int
  -- Simplify exp(-(-ε⁻¹) * εN) = exp(N)
  have h_exp_simp : exp (-(-ε⁻¹) * (ε * N)) = exp N := by
    congr 1
    field_simp
  -- mgf of sum = product of mgfs
  have h_mgf_sum : mgf (fun ω => ∑ i, X i ω) μ (-ε⁻¹) = ∏ i, mgf (X i) μ (-ε⁻¹) := by
    have := iIndepFun.mgf_sum (t := -ε⁻¹) (s := Finset.univ) hX_indep hX_meas
    convert this using 2
    ext ω
    simp only [Finset.sum_apply]
  -- Each mgf bounded by ε
  have h_mgf_bound (i : ι) : mgf (X i) μ (-ε⁻¹) ≤ ε := by
    haveI := hX_pdf i
    have h := mgf_neg_le_inv_of_pdf_bounded (hX_meas i) (hX_nn i) (hX_pdf_le i) ε⁻¹ ht
    simp only [one_div] at h
    convert h using 2; field_simp
  -- Product bound
  have h_prod_bound : ∏ i, mgf (X i) μ (-ε⁻¹) ≤ ε ^ N := by
    calc ∏ i, mgf (X i) μ (-ε⁻¹)
        ≤ ∏ _i : ι, ε := Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => h_mgf_bound i)
      _ = ε ^ N := by simp only [Finset.prod_const, Finset.card_univ, hN]
  -- Final calculation
  calc (μ {ω : Ω | (∑ i : ι, X i ω) ≤ ε * N}).toReal
      ≤ exp (-(-ε⁻¹) * (ε * N)) * mgf (fun ω => ∑ i, X i ω) μ (-ε⁻¹) := h_markov
    _ = exp N * mgf (fun ω => ∑ i, X i ω) μ (-ε⁻¹) := by rw [h_exp_simp]
    _ = exp N * ∏ i, mgf (X i) μ (-ε⁻¹) := by rw [h_mgf_sum]
    _ ≤ exp N * ε ^ N := mul_le_mul_of_nonneg_left h_prod_bound (exp_pos _).le
    _ = (exp 1 * ε) ^ N := by
        have h : exp N = (exp 1 : ℝ) ^ N := by
          rw [← exp_nat_mul]; ring_nf
        rw [h, mul_comm ((exp 1) ^ N), ← mul_pow, mul_comm]
end SmallBallProbability
