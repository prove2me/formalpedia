-- Prove2me | solution 1 for GaussianSobolev.cutoff_L2_convergence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:52.146679+00:00
-- url     : https://prove2.me/submissions/b07bd880-34a7-4367-ae70-77467c941b63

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
theorem _root_.solution (f : E n → ℝ) (hf : MemLp f 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R => eLpNorm (f - f * smoothCutoffR R) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
  -- Rewrite: f - f·χ_R = f·(1 - χ_R)
  have heq : ∀ R : ℝ, ∀ x : E n, (f - f * (smoothCutoffR (n := n) R)) x = f x * (1 - smoothCutoffR R x) := by
    intro R x
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  -- It suffices to show eLpNorm of f·(1-χ_R) → 0
  simp_rw [funext (heq _)]
  -- Key fact: |1 - χ_R(x)| ≤ 1
  have h_one_sub_bound : ∀ R, ∀ x : E n, |1 - smoothCutoffR R x| ≤ 1 := by
    intro R x
    have h0 : 0 ≤ smoothCutoffR R x := smoothCutoffR_nonneg R x
    have h1 : smoothCutoffR R x ≤ 1 := smoothCutoffR_le_one R x
    rw [abs_le]
    constructor
    · linarith
    · linarith
  -- Pointwise convergence: (1 - χ_R)(x) → 0 for all x
  have h_ptwise : ∀ x : E n, Filter.Tendsto (fun R => 1 - smoothCutoffR (n := n) R x) Filter.atTop (nhds 0) := by
    intro x
    have htends : Filter.Tendsto (fun R => smoothCutoffR R x) Filter.atTop (nhds 1) :=
      smoothCutoffR_tendsto_one x
    have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) htends
    simp only [sub_self] at hsub
    exact hsub

  -- First, show that |f|² is integrable (i.e., ∫⁻ |f|² < ∞)
  have hf_sq_int : ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂(stdGaussianE n) < ⊤ := by
    have hlt := hf.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at hlt
    simp only [ENNReal.toReal_ofNat, one_div, enorm_eq_nnnorm] at hlt
    by_contra habs
    push Not at habs
    rw [eq_top_iff.mpr habs, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hlt
    exact (lt_irrefl ⊤) hlt

  -- Apply dominated convergence via eLpNorm characterization
  -- Define the integrand functions
  let F : ℝ → E n → ℝ≥0∞ := fun R x => (‖f x * (1 - smoothCutoffR R x)‖₊ : ℝ≥0∞) ^ (2 : ℝ)
  let bound : E n → ℝ≥0∞ := fun x => (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ)

  -- Use the strongly measurable representative of f
  let f' := hf.aestronglyMeasurable.mk f
  have hf'_meas : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf'_eq : f =ᵐ[stdGaussianE n] f' := hf.aestronglyMeasurable.ae_eq_mk

  -- Define F' using the measurable representative
  let F' : ℝ → E n → ℝ≥0∞ := fun R x => (‖f' x * (1 - smoothCutoffR R x)‖₊ : ℝ≥0∞) ^ (2 : ℝ)

  -- Measurability of F' R
  have hF'_meas : ∀ R, Measurable (F' R) := by
    intro R
    apply Measurable.pow_const
    apply Measurable.coe_nnreal_ennreal
    apply Measurable.nnnorm
    apply hf'_meas.measurable.mul
    apply Measurable.sub measurable_const
    -- smoothCutoffR R is continuous for any R (composition of continuous functions)
    have hχR_cont : Continuous (smoothCutoffR (n := n) R) := by
      unfold smoothCutoffR
      exact smoothCutoff_contDiff.continuous.comp (continuous_norm.div_const R)
    exact hχR_cont.measurable

  -- F = F' ae
  have hFF'_ae : ∀ R, F R =ᵐ[stdGaussianE n] F' R := by
    intro R
    filter_upwards [hf'_eq] with x hx
    simp only [F, F']
    rw [hx]

  -- lintegral F R = lintegral F' R (by ae equality)
  have hlintegral_eq : ∀ R, ∫⁻ x, F R x ∂(stdGaussianE n) = ∫⁻ x, F' R x ∂(stdGaussianE n) := by
    intro R
    exact MeasureTheory.lintegral_congr_ae (hFF'_ae R)

  -- bound' using f' instead of f (for DCT)
  let bound' : E n → ℝ≥0∞ := fun x => (‖f' x‖₊ : ℝ≥0∞) ^ (2 : ℝ)

  -- bound = bound' ae
  have hbound_ae : bound =ᵐ[stdGaussianE n] bound' := by
    filter_upwards [hf'_eq] with x hx
    simp only [bound, bound']
    rw [hx]

  -- Domination: F' R x ≤ bound' x (pointwise for all x)
  have hF'_le : ∀ R, ∀ x, F' R x ≤ bound' x := by
    intro R x
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 2)
    simp only [ENNReal.coe_le_coe]
    have h1sub := h_one_sub_bound R x
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |f' x * (1 - smoothCutoffR R x)| = |f' x| * |1 - smoothCutoffR R x| := abs_mul _ _
      _ ≤ |f' x| * 1 := by apply mul_le_mul_of_nonneg_left h1sub (abs_nonneg _)
      _ = |f' x| := mul_one _

  -- Bound' is integrable
  have hbound'_int : ∫⁻ x, bound' x ∂(stdGaussianE n) ≠ ⊤ := by
    rw [← MeasureTheory.lintegral_congr_ae hbound_ae]
    exact ne_top_of_lt hf_sq_int

  -- Pointwise convergence: F' R x → 0
  have hF'_tendsto : ∀ x, Filter.Tendsto (fun R => F' R x) Filter.atTop (nhds 0) := by
    intro x
    simp only [F']
    -- f' x * (1 - smoothCutoffR R x) → 0 because (1 - smoothCutoffR R x) → 0
    have h1 : Filter.Tendsto (fun R => f' x * (1 - smoothCutoffR R x)) Filter.atTop (nhds 0) := by
      rw [← mul_zero (f' x)]
      exact Filter.Tendsto.const_mul (f' x) (h_ptwise x)
    have h2 : Filter.Tendsto (fun R => ‖f' x * (1 - smoothCutoffR R x)‖₊) Filter.atTop (nhds (0 : ℝ≥0)) := by
      rw [← @nnnorm_zero ℝ _]
      exact Filter.Tendsto.nnnorm h1
    have h3 : Filter.Tendsto (fun R => (‖f' x * (1 - smoothCutoffR R x)‖₊ : ℝ≥0∞)) Filter.atTop (nhds 0) := by
      exact ENNReal.tendsto_coe.mpr h2
    -- (‖·‖₊ : ℝ≥0∞) → 0 implies (‖·‖₊)^2 → 0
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

  -- Convert lintegral → 0 to eLpNorm → 0 using eLpNorm = (∫⁻ |·|²)^(1/2)
  -- eLpNorm g 2 μ = (∫⁻ |g|²)^(1/2), so eLpNorm → 0 iff lintegral → 0
  have heLpNorm_eq : ∀ R, eLpNorm (fun x => f x * (1 - smoothCutoffR R x)) 2 (stdGaussianE n) =
      (∫⁻ x, F R x ∂(stdGaussianE n)) ^ (2⁻¹ : ℝ) := by
    intro R
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    simp only [ENNReal.toReal_ofNat, one_div, enorm_eq_nnnorm, F]
  simp only [heLpNorm_eq]
  -- rpow (1/2) is continuous, so if lintegral → 0 then lintegral^(1/2) → 0
  have h_rpow_tendsto : Filter.Tendsto (fun R => (∫⁻ x, F R x ∂(stdGaussianE n)) ^ (2⁻¹ : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    have h_cont : Continuous (fun x : ℝ≥0∞ => x ^ (2⁻¹ : ℝ)) := ENNReal.continuous_rpow_const
    rw [← h0]
    exact h_cont.tendsto 0 |>.comp hlintegral_tendsto
  exact h_rpow_tendsto
end GaussianSobolev
