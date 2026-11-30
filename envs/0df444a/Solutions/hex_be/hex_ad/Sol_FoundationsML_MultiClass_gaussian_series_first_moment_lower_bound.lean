-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_series_first_moment_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:27:40.642181+00:00
-- url     : https://prove2.me/submissions/efa36f46-808f-45f0-ab8e-4e4089ebf133

import Mathlib

open MeasureTheory ProbabilityTheory Finset Real

namespace GA2Aux

lemma half_line : ∫ x in Set.Ioi (0 : ℝ), x * rexp (-x ^ 2 / 2) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have e : ∀ x : ℝ, x ^ (1 : ℝ) * rexp (-(1 / 2) * x ^ (2 : ℝ)) = x * rexp (-x ^ 2 / 2) := by
    intro x; rw [Real.rpow_one, Real.rpow_two]; congr 2; ring
  simp only [e] at h
  rw [h]
  norm_num [Real.Gamma_one]

lemma abs_gauss : ∫ y, |y| ∂(gaussianReal 0 1) = Real.sqrt (2 / π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, sub_zero, mul_one]
  have h1 : (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * |x|) =
      fun x => (√(2 * π))⁻¹ * ((fun t => t * rexp (-t ^ 2 / 2)) |x|) := by
    funext x; simp only [sq_abs]; ring
  rw [h1, integral_const_mul, integral_comp_abs (f := fun t => t * rexp (-t ^ 2 / 2)), half_line]
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hs2p : 0 < √2 := by positivity
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_div' 2 pi_pos.le]
  field_simp
  linarith [hs2]

lemma law_lin {ι : Type} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun g => ∑ i, a i * g i) =
      gaussianReal 0 ⟨∑ i, a i ^ 2, sum_nonneg fun i _ => sq_nonneg _⟩ := by
  set L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (WithLp.toLp 2 a) with hL
  have hfun : (fun g : ι → ℝ => ∑ i, a i * g i) = L ∘ (WithLp.toLp 2) := by
    funext g; simp [L, PiLp.inner_apply, mul_comm]
  rw [hfun, ← Measure.map_map L.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 1
  ext
  simp only [hL, innerSL_apply_norm, EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Real.coe_toNNReal']
  refine (max_eq_left (sum_nonneg fun i _ => sq_nonneg _)).trans ?_
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma abs_lin {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∫ g, |∑ i, a i * g i| ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (2 / π) := by
  have hmeas : Measurable (fun g : ι → ℝ => ∑ i, a i * g i) := by fun_prop
  rw [← integral_map hmeas.aemeasurable continuous_abs.aestronglyMeasurable, law_lin]
  set σ := Real.sqrt (∑ i, a i ^ 2) with hσ
  have hg : gaussianReal 0 ⟨∑ i, a i ^ 2, sum_nonneg fun i _ => sq_nonneg _⟩ =
      (gaussianReal 0 1).map (fun y => σ * y) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    show (∑ i, a i ^ 2) = σ ^ 2
    rw [hσ, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (a i))]
  rw [hg, integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
  simp only [abs_mul]
  rw [integral_const_mul, abs_gauss, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma lin_integrable {ι : Type} [Fintype ι] (a : ι → ℝ) :
    Integrable (fun g : ι → ℝ => |∑ i, a i * g i|) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h : Integrable (fun g : ι → ℝ => ∑ i, a i * g i) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_finsetSum _ fun i _ => (((memLp_id_gaussianReal 1).comp_measurePreserving
      (measurePreserving_eval _ i)).integrable le_rfl).const_mul (a i)
  exact h.abs

end GA2Aux

open GA2Aux

theorem solution {ι : Type} [Fintype ι] {d : ℕ} (v : ι → EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (2 / π) * Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤
      ∫ g, ‖∑ i, g i • v i‖ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set μ := Measure.pi fun _ : ι => gaussianReal 0 1 with hμ
  set Y : Fin d → (ι → ℝ) → ℝ := fun r g => ∑ i, v i r * g i with hY
  have hnorm : ∀ g : ι → ℝ, ‖∑ i, g i • v i‖ = Real.sqrt (∑ r, Y r g ^ 2) := by
    intro g; rw [EuclideanSpace.norm_eq]; simp [hY, mul_comm]
  set a : Fin d → ℝ := fun r => ∫ g, |Y r g| ∂μ with ha
  have ha_eq : ∀ r, a r = Real.sqrt (∑ i, v i r ^ 2) * Real.sqrt (2 / π) := fun r => abs_lin _
  set A := Real.sqrt (∑ r, a r ^ 2) with hA
  have hsum : ∑ r, a r ^ 2 = 2 / π * ∑ i, ‖v i‖ ^ 2 := by
    simp_rw [ha_eq, mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      Real.sq_sqrt (div_pos two_pos pi_pos).le]
    rw [← sum_mul, mul_comm, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun r _ => sq_nonneg _)]
    simp
  have hlhs : Real.sqrt (2 / π) * Real.sqrt (∑ i, ‖v i‖ ^ 2) = A := by
    rw [hA, hsum, Real.sqrt_mul (div_pos two_pos pi_pos).le]
  rw [hlhs]
  simp_rw [hnorm]
  -- A^2 = Σ a_r ∫|Y_r| = ∫ Σ a_r |Y_r| ≤ ∫ A * sqrt(Σ Y^2)
  have hint : ∀ r, Integrable (fun g => |Y r g|) μ := fun r => lin_integrable _
  have hmeasS : Continuous (fun g : ι → ℝ => Real.sqrt (∑ r, Y r g ^ 2)) := by
    simp only [hY]; fun_prop
  have hintS : Integrable (fun g => Real.sqrt (∑ r, Y r g ^ 2)) μ := by
    refine (integrable_finsetSum univ fun r _ => hint r).mono' hmeasS.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun g => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (∑ r, Y r g ^ 2) ≤ Real.sqrt ((∑ r, |Y r g|) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [sq, sum_mul_sum]
          calc ∑ r, Y r g ^ 2 = ∑ r, |Y r g| * |Y r g| := by simp [sq, abs_mul_abs_self]
            _ ≤ ∑ r, ∑ s, |Y r g| * |Y s g| := sum_le_sum fun r _ =>
                single_le_sum (f := fun s => |Y r g| * |Y s g|)
                  (fun s _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ r)
      _ = ∑ r, |Y r g| := Real.sqrt_sq (sum_nonneg fun r _ => abs_nonneg _)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  rcases hA0.eq_or_lt with h0 | hApos
  · rw [← h0]; exact integral_nonneg fun g => Real.sqrt_nonneg _
  · have hkey : A ^ 2 ≤ A * ∫ g, Real.sqrt (∑ r, Y r g ^ 2) ∂μ := by
      calc A ^ 2 = ∑ r, a r * a r := by rw [hA, Real.sq_sqrt (sum_nonneg fun r _ => sq_nonneg _)]; simp [sq]
        _ = ∫ g, ∑ r, a r * |Y r g| ∂μ := by
            rw [integral_finsetSum _ fun r _ => (hint r).const_mul (a r)]
            simp_rw [integral_const_mul]
            rfl
        _ ≤ ∫ g, A * Real.sqrt (∑ r, Y r g ^ 2) ∂μ := by
            apply integral_mono (integrable_finsetSum _ fun r _ => (hint r).const_mul (a r))
              (hintS.const_mul A)
            intro g
            have h := Real.sum_mul_le_sqrt_mul_sqrt univ a (fun r => |Y r g|)
            simp only [sq_abs] at h
            exact h
        _ = A * ∫ g, Real.sqrt (∑ r, Y r g ^ 2) ∂μ := integral_const_mul _ _
    nlinarith
