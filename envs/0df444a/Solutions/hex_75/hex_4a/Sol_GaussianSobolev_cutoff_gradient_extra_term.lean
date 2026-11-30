-- Prove2me | solution 1 for GaussianSobolev.cutoff_gradient_extra_term
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:59.45662+00:00
-- url     : https://prove2.me/submissions/7d9a4e24-66d5-4983-93b2-d6d9f941c262

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Theorems.hex_1d.hex_2d.Thm_GaussianSobolev_smoothCutoff_deriv_bounded
import Theorems.hex_06.hex_51.Thm_GaussianSobolev_fderiv_norm_div_bound
import Theorems.hex_c1.hex_17.Thm_GaussianSobolev_smoothCutoffR_eq_one_of_norm_le
import Theorems.hex_c4.hex_88.Thm_GaussianSobolev_smoothCutoff_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ) (hf : MemLp f 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
  -- Use squeeze theorem: 0 ≤ ||f·∇χ_R||_2 ≤ (C/R) ||f||_2 → 0
  -- Get the constant C from smoothCutoff_deriv_bounded (using choose directly)
  let C := smoothCutoff_deriv_bounded.choose
  have hC_pos : 0 < C := smoothCutoff_deriv_bounded.choose_spec.1
  have hC_bound : ∀ x : ℝ, ‖deriv smoothCutoff x‖ ≤ C := smoothCutoff_deriv_bounded.choose_spec.2
  -- For R > 0, derive the bound for smoothCutoffR (inline the key steps from smoothCutoffR_fderiv_bound)
  have hbound : ∀ R : ℝ, 0 < R → ∀ x : E n, ‖fderiv ℝ (smoothCutoffR (n := n) R) x‖ ≤ C / R := by
    intro R hR x
    by_cases hxR : ‖x‖ < R
    · -- Case: ‖x‖ < R, smoothCutoffR R is locally constant = 1 near x
      have h_eq : ∀ᶠ y in nhds x, smoothCutoffR (n := n) R y = 1 := by
        have hradius : 0 < R - ‖x‖ := by linarith
        refine Metric.eventually_nhds_iff.mpr ⟨R - ‖x‖, hradius, ?_⟩
        intro y hy
        apply smoothCutoffR_eq_one_of_norm_le hR
        rw [dist_eq_norm] at hy
        have hcalc : ‖y‖ < R := calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
          _ < ‖x‖ + (R - ‖x‖) := add_lt_add_right hy ‖x‖
          _ = R := by ring
        exact le_of_lt hcalc
      have hfderiv_eq : fderiv ℝ (smoothCutoffR (n := n) R) x = 0 := by
        have hconst : fderiv ℝ (fun _ : E n => (1 : ℝ)) x = 0 := by simp
        exact Filter.EventuallyEq.fderiv_eq (h_eq.mono fun y hy => hy) |>.trans hconst
      rw [hfderiv_eq, norm_zero]
      exact div_nonneg (le_of_lt hC_pos) (le_of_lt hR)
    · -- Case: ‖x‖ ≥ R, use chain rule
      push Not at hxR
      have hx_ne : x ≠ 0 := by intro habs; rw [habs, norm_zero] at hxR; linarith
      have h_norm_diff : DifferentiableAt ℝ (fun y : E n => ‖y‖ / R) x := by
        have h1 : DifferentiableAt ℝ (fun y : E n => ‖y‖) x :=
          (contDiffAt_norm ℝ hx_ne).differentiableAt WithTop.top_ne_zero
        have h2 : DifferentiableAt ℝ (fun y : E n => ‖y‖ * R⁻¹) x := h1.mul_const R⁻¹
        convert h2 using 1
        ext y
        rw [div_eq_mul_inv]
      have h_cutoff_diff : DifferentiableAt ℝ smoothCutoff (‖x‖ / R) :=
        smoothCutoff_contDiff.differentiable (WithTop.coe_ne_zero.mpr WithTop.top_ne_zero) (‖x‖ / R)
      have hchain : fderiv ℝ (smoothCutoffR (n := n) R) x =
          fderiv ℝ smoothCutoff (‖x‖ / R) ∘L fderiv ℝ (fun y : E n => ‖y‖ / R) x := by
        unfold smoothCutoffR
        exact fderiv_comp x h_cutoff_diff h_norm_diff
      rw [hchain]
      calc ‖fderiv ℝ smoothCutoff (‖x‖ / R) ∘L fderiv ℝ (fun y : E n => ‖y‖ / R) x‖
          ≤ ‖fderiv ℝ smoothCutoff (‖x‖ / R)‖ * ‖fderiv ℝ (fun y : E n => ‖y‖ / R) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * (1 / R) := by
            apply mul_le_mul
            · have heq : fderiv ℝ smoothCutoff (‖x‖ / R) = (deriv smoothCutoff (‖x‖ / R)) • (1 : ℝ →L[ℝ] ℝ) := by
                ext
                simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
                rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
              rw [heq, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
              calc |deriv smoothCutoff (‖x‖ / R)| = ‖deriv smoothCutoff (‖x‖ / R)‖ := (Real.norm_eq_abs _).symm
                _ ≤ C := hC_bound (‖x‖ / R)
            · exact fderiv_norm_div_bound hR x
            · exact norm_nonneg _
            · exact le_of_lt hC_pos
        _ = C / R := by ring
  -- Filter approach: show eLpNorm converges to 0 using squeeze
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  -- We need eLpNorm ≤ ε for R large enough
  -- Since eLpNorm (f·∇χ_R) ≤ (C/R) * eLpNorm f, we need C/R * ||f||_2 ≤ ε
  -- i.e., R ≥ C * ||f||_2 / ε
  by_cases hf_zero : eLpNorm f 2 (stdGaussianE n) = 0
  · -- If ||f||_2 = 0, then f = 0 a.e., so f·∇χ_R = 0 a.e.
    use 1
    intro R hR
    have hf_ae : f =ᵐ[stdGaussianE n] (fun _ => (0 : ℝ)) :=
        (eLpNorm_eq_zero_iff hf.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hf_zero
    have hgoal_ae : (fun x => f x • fderiv ℝ (smoothCutoffR R) x) =ᵐ[stdGaussianE n]
        (fun _ : E n => (0 : E n →L[ℝ] ℝ)) := by
      filter_upwards [hf_ae] with x hx
      rw [hx, zero_smul]
    have h1 : eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n) =
        eLpNorm (fun _ : E n => (0 : E n →L[ℝ] ℝ)) 2 (stdGaussianE n) := eLpNorm_congr_ae hgoal_ae
    have h2 : eLpNorm (fun _ : E n => (0 : E n →L[ℝ] ℝ)) 2 (stdGaussianE n) = 0 :=
      eLpNorm_zero' (α := E n) (ε := E n →L[ℝ] ℝ) (p := 2) (μ := stdGaussianE n)
    rw [h1, h2]
    exact le_of_lt hε
  · -- If ||f||_2 ≠ 0
    have hf_ne_top : eLpNorm f 2 (stdGaussianE n) ≠ ⊤ := hf.eLpNorm_lt_top.ne
    -- For R > C * ||f||_2 / ε, we have (C/R) * ||f||_2 < ε
    -- We use: eLpNorm (f·∇χ_R) ≤ (C/R) * eLpNorm f
    set M := C.toNNReal
    -- We need R such that C/R * ||f|| ≤ ε
    -- i.e., C * ||f|| ≤ ε * R, i.e., R ≥ C * ||f|| / ε
    use max (1 : ℝ) ((C * (eLpNorm f 2 (stdGaussianE n)).toReal) / ε.toReal + 1)
    intro R hR
    have hR_pos : 0 < R := by
      calc (0 : ℝ) < 1 := by norm_num
        _ ≤ max (1 : ℝ) _ := le_max_left _ _
        _ ≤ R := hR
    -- Bound eLpNorm (f·∇χ_R) ≤ (C/R) * eLpNorm f using ENNReal.ofReal
    have hCR_nneg : 0 ≤ C / R := div_nonneg (le_of_lt hC_pos) (le_of_lt hR_pos)
    have hfact : ∀ x : E n, ‖f x • fderiv ℝ (smoothCutoffR R) x‖ ≤ (C / R) * ‖f x‖ := by
      intro x
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      calc ‖fderiv ℝ (smoothCutoffR R) x‖ * |f x|
          ≤ (C / R) * |f x| := mul_le_mul_of_nonneg_right (hbound R hR_pos x) (abs_nonneg _)
        _ = (C / R) * ‖f x‖ := by rw [Real.norm_eq_abs]
    -- Key bound: (C/R) * ||f||.toReal < ε.toReal for R large enough
    have hR_bound : R > C * (eLpNorm f 2 (stdGaussianE n)).toReal / ε.toReal := by
      calc R ≥ max (1 : ℝ) ((C * (eLpNorm f 2 (stdGaussianE n)).toReal) / ε.toReal + 1) := hR
        _ ≥ (C * (eLpNorm f 2 (stdGaussianE n)).toReal) / ε.toReal + 1 := le_max_right _ _
        _ > (C * (eLpNorm f 2 (stdGaussianE n)).toReal) / ε.toReal := by linarith
    by_cases hε_top : ε = ⊤
    · simp only [hε_top, le_top]
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hε_top
      have key : C / R * (eLpNorm f 2 (stdGaussianE n)).toReal < ε.toReal := by
        have hε_ne : ε.toReal ≠ 0 := ne_of_gt hε_pos
        -- From hR_bound: R > C * ||f|| / ε, we get C * ||f|| / R < ε
        calc C / R * (eLpNorm f 2 (stdGaussianE n)).toReal
            = C * (eLpNorm f 2 (stdGaussianE n)).toReal / R := by ring
          _ < ε.toReal := by
              rw [div_lt_iff₀ hR_pos]
              -- From R > C * ||f|| / ε, multiply by ε to get R * ε > C * ||f||
              have h1 : R * ε.toReal > C * (eLpNorm f 2 (stdGaussianE n)).toReal := by
                have := mul_lt_mul_of_pos_right hR_bound hε_pos
                rwa [div_mul_cancel₀ _ hε_ne] at this
              linarith
      -- Use eLpNorm_mono and the pointwise bound
      have heLpNorm_le : eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n)
          ≤ ENNReal.ofReal (C / R) * eLpNorm f 2 (stdGaussianE n) := by
        calc eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n)
            ≤ eLpNorm (fun x => (C / R) * ‖f x‖) 2 (stdGaussianE n) := by
              apply MeasureTheory.eLpNorm_mono_real
              intro x
              exact hfact x
          _ = ENNReal.ofReal (C / R) * eLpNorm (fun x => ‖f x‖) 2 (stdGaussianE n) := by
              -- Use eLpNorm_const_smul: ||c • f||_p = ||c||ₑ * ||f||_p
              have h1 : (fun x => (C / R) * ‖f x‖) = (C / R) • (fun x => ‖f x‖) := by
                ext x; simp [smul_eq_mul]
              rw [h1, eLpNorm_const_smul]
              congr 1
              -- Show ||C/R||ₑ = ENNReal.ofReal (C / R)
              exact Real.enorm_eq_ofReal hCR_nneg
          _ = ENNReal.ofReal (C / R) * eLpNorm f 2 (stdGaussianE n) := by
              congr 1
              exact eLpNorm_norm (f := f)
      calc eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n)
          ≤ ENNReal.ofReal (C / R) * eLpNorm f 2 (stdGaussianE n) := heLpNorm_le
        _ = ENNReal.ofReal (C / R) * ENNReal.ofReal (eLpNorm f 2 (stdGaussianE n)).toReal := by
            rw [ENNReal.ofReal_toReal hf_ne_top]
        _ = ENNReal.ofReal ((C / R) * (eLpNorm f 2 (stdGaussianE n)).toReal) := by
            rw [← ENNReal.ofReal_mul hCR_nneg]
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (le_of_lt key)
        _ = ε := ENNReal.ofReal_toReal hε_top
end GaussianSobolev
