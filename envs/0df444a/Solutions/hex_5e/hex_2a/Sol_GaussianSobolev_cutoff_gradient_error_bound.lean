-- Prove2me | solution 1 for GaussianSobolev.cutoff_gradient_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:55.865625+00:00
-- url     : https://prove2.me/submissions/d9b6f5bc-3e9e-4e87-bb1c-a386e4558fbf

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Theorems.hex_bf.hex_1c.Thm_GaussianSobolev_smoothCutoffR_le_one
import Theorems.hex_6d.hex_d8.Thm_GaussianSobolev_smoothCutoffR_nonneg
import Theorems.hex_9b.hex_46.Thm_GaussianSobolev_smoothCutoffR_tendsto_one
import Theorems.hex_c4.hex_88.Thm_GaussianSobolev_smoothCutoff_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ)
    (hf_grad : MemLp (fun x => fderiv ℝ f x) 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        eLpNorm (fun x => (1 - smoothCutoffR R x) • fderiv ℝ f x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by

  -- Key fact: |1 - χ_R(x)| ≤ 1
  have h_one_sub_bound : ∀ R, ∀ x : E n, |1 - smoothCutoffR R x| ≤ 1 := by
    intro R x
    have h0 : 0 ≤ smoothCutoffR R x := smoothCutoffR_nonneg R x
    have h1 : smoothCutoffR R x ≤ 1 := smoothCutoffR_le_one R x
    rw [abs_le]
    constructor <;> linarith

  -- Pointwise convergence: (1 - χ_R)(x) → 0 for all x
  have h_ptwise : ∀ x : E n, Filter.Tendsto (fun R => 1 - smoothCutoffR (n := n) R x) Filter.atTop (nhds 0) := by
    intro x
    have htends : Filter.Tendsto (fun R => smoothCutoffR R x) Filter.atTop (nhds 1) :=
      smoothCutoffR_tendsto_one x
    have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) htends
    simp only [sub_self] at hsub
    exact hsub

  -- Apply dominated convergence (similar structure to cutoff_L2_convergence)

  -- Define integrand and bound
  let g := fun x => fderiv ℝ f x
  let F : ℝ → E n → ℝ≥0∞ := fun R x => (‖(1 - smoothCutoffR R x) • g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
  let bound : E n → ℝ≥0∞ := fun x => (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)

  -- Use measurable representative of g
  let g' := hf_grad.aestronglyMeasurable.mk g
  have hg'_meas : StronglyMeasurable g' := hf_grad.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_eq : g =ᵐ[stdGaussianE n] g' := hf_grad.aestronglyMeasurable.ae_eq_mk

  let F' : ℝ → E n → ℝ≥0∞ := fun R x => (‖(1 - smoothCutoffR R x) • g' x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
  let bound' : E n → ℝ≥0∞ := fun x => (‖g' x‖₊ : ℝ≥0∞) ^ (2 : ℝ)

  -- F' R is measurable
  have hF'_meas : ∀ R, Measurable (F' R) := by
    intro R
    apply Measurable.pow_const
    apply Measurable.coe_nnreal_ennreal
    apply Measurable.nnnorm
    have hχR_cont : Continuous (smoothCutoffR (n := n) R) := by
      unfold smoothCutoffR
      exact smoothCutoff_contDiff.continuous.comp (continuous_norm.div_const R)
    exact (measurable_const.sub hχR_cont.measurable).smul hg'_meas.measurable

  -- F = F' ae and lintegral equality
  have hFF'_ae : ∀ R, F R =ᵐ[stdGaussianE n] F' R := by
    intro R
    filter_upwards [hg'_eq] with x hx
    show (‖(1 - smoothCutoffR R x) • g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
         (‖(1 - smoothCutoffR R x) • g' x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
    rw [hx]

  have hlintegral_eq : ∀ R, ∫⁻ x, F R x ∂(stdGaussianE n) = ∫⁻ x, F' R x ∂(stdGaussianE n) := by
    intro R
    exact MeasureTheory.lintegral_congr_ae (hFF'_ae R)

  -- Bound' is integrable
  have hbound_ae : bound =ᵐ[stdGaussianE n] bound' := by
    filter_upwards [hg'_eq] with x hx
    show (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) = (‖g' x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
    rw [hx]

  have hg_sq_int : ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂(stdGaussianE n) < ⊤ := by
    have hlt := hf_grad.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at hlt
    simp only [ENNReal.toReal_ofNat, one_div, enorm_eq_nnnorm, g] at hlt ⊢
    by_contra habs
    push Not at habs
    rw [eq_top_iff.mpr habs, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hlt
    exact (lt_irrefl ⊤) hlt

  have hbound'_int : ∫⁻ x, bound' x ∂(stdGaussianE n) ≠ ⊤ := by
    rw [← MeasureTheory.lintegral_congr_ae hbound_ae]
    exact ne_top_of_lt hg_sq_int

  -- Domination: F' R x ≤ bound' x
  have hF'_le : ∀ R, ∀ x, F' R x ≤ bound' x := by
    intro R x
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 2)
    simp only [ENNReal.coe_le_coe]
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    rw [norm_smul, Real.norm_eq_abs]
    calc |1 - smoothCutoffR R x| * ‖g' x‖
        ≤ 1 * ‖g' x‖ := by apply mul_le_mul_of_nonneg_right (h_one_sub_bound R x) (norm_nonneg _)
      _ = ‖g' x‖ := one_mul _

  -- Pointwise convergence: F' R x → 0
  have hF'_tendsto : ∀ x, Filter.Tendsto (fun R => F' R x) Filter.atTop (nhds 0) := by
    intro x
    simp only [F']
    have h1 : Filter.Tendsto (fun R => (1 - smoothCutoffR R x) • g' x) Filter.atTop (nhds 0) := by
      rw [← zero_smul ℝ (g' x)]
      exact Filter.Tendsto.smul (h_ptwise x) tendsto_const_nhds
    have h2 : Filter.Tendsto (fun R => ‖(1 - smoothCutoffR R x) • g' x‖₊) Filter.atTop (nhds (0 : ℝ≥0)) := by
      rw [← @nnnorm_zero (E n →L[ℝ] ℝ) _]
      exact Filter.Tendsto.nnnorm h1
    have h3 : Filter.Tendsto (fun R => (‖(1 - smoothCutoffR R x) • g' x‖₊ : ℝ≥0∞)) Filter.atTop (nhds 0) := by
      exact ENNReal.tendsto_coe.mpr h2
    have h0_pow : (0 : ℝ≥0∞) ^ (2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [← h0_pow]
    exact (ENNReal.continuous_rpow_const.tendsto 0).comp h3

  -- Apply DCT to F' to get lintegral F' → 0
  have hlintegral'_tendsto : Filter.Tendsto (fun R => ∫⁻ x, F' R x ∂(stdGaussianE n))
      Filter.atTop (nhds 0) := by
    have hDCT := MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence bound'
        (Filter.Eventually.of_forall hF'_meas)
        (Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall (hF'_le R))
        hbound'_int
        (Filter.Eventually.of_forall hF'_tendsto)
    simp only [MeasureTheory.lintegral_zero] at hDCT
    exact hDCT

  -- lintegral F → 0 (via lintegral F = lintegral F')
  have hlintegral_tendsto : Filter.Tendsto (fun R => ∫⁻ x, F R x ∂(stdGaussianE n))
      Filter.atTop (nhds 0) := by
    simp only [hlintegral_eq]
    exact hlintegral'_tendsto

  -- Convert lintegral → 0 to eLpNorm → 0
  have heLpNorm_eq : ∀ R, eLpNorm (fun x => (1 - smoothCutoffR R x) • fderiv ℝ f x) 2 (stdGaussianE n) =
      (∫⁻ x, F R x ∂(stdGaussianE n)) ^ (2⁻¹ : ℝ) := by
    intro R
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    simp only [ENNReal.toReal_ofNat, one_div, enorm_eq_nnnorm, F, g]
  simp only [heLpNorm_eq]
  have h_rpow_tendsto : Filter.Tendsto (fun R => (∫⁻ x, F R x ∂(stdGaussianE n)) ^ (2⁻¹ : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    have h_cont : Continuous (fun x : ℝ≥0∞ => x ^ (2⁻¹ : ℝ)) := ENNReal.continuous_rpow_const
    rw [← h0]
    exact h_cont.tendsto 0 |>.comp hlintegral_tendsto
  exact h_rpow_tendsto
end GaussianSobolev
