-- Prove2me | solution 1 for GeoRobustLearn.proposition_5_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:10:13.445215+00:00
-- url     : https://prove2.me/submissions/1a2d2873-19bc-4149-96b1-5fa4c91aa4d6

import Definitions.hex_c0.hex_20.Def_GeoRobustLearn_OffsetLift
import Definitions.hex_fc.hex_d2.Def_GeoRobustLearn_CertDefect

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn.Dev.Calc

open GeoLipLearn.Agnostic GeoRobustLearn

theorem diff_evalPoly {n : ℕ} (Q : Poly n) : Differentiable ℝ (evalPoly Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have e : evalPoly (MvPolynomial.C a : Poly n) = fun _ => a := by
      ext x; simp [evalPoly]
    rw [e]; exact differentiable_const a
  | add p q hp hq =>
    have e : evalPoly (p + q) = fun x => evalPoly p x + evalPoly q x := by
      ext x; simp [evalPoly]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have hx : Differentiable ℝ (fun x : Space n => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space n →L[ℝ] ℝ).differentiable
    have e : evalPoly (p * MvPolynomial.X i) = fun x => evalPoly p x * x i := by
      ext x; simp [evalPoly]
    rw [e]; exact hp.mul hx

end GeoRobustLearn.Dev.Calc
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Deriv

open GeoLipLearn.Agnostic GeoRobustLearn

theorem one_add_pow_le (r : ℝ) (hr : 0 ≤ r) (N : ℕ) : (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + r ^ N) := by
        have : 0 ≤ r ^ N := pow_nonneg hr N
        nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]
  · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * r ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + r ^ N) := by
        have : 0 ≤ r ^ N := pow_nonneg hr N
        nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]

instance gaussianIsGaussian (n : ℕ) : IsGaussian (gaussian n) := by
  unfold gaussian; infer_instance

instance gaussianIsProb (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  unfold gaussian; infer_instance

theorem integrable_moment (n N : ℕ) :
    Integrable (fun w : Space n => (1 + ‖w‖) ^ N) (gaussian n) := by
  have hm : MemLp (id : Space n → Space n) (N : ℝ≥0∞) (gaussian n) :=
    ProbabilityTheory.IsGaussian.memLp_id (gaussian n) N (by simp)
  have h1 : Integrable (fun w : Space n => ‖w‖ ^ N) (gaussian n) := hm.integrable_norm_pow'
  have h2 : Integrable (fun w : Space n => (2:ℝ) ^ N * (1 + ‖w‖ ^ N)) (gaussian n) :=
    (((integrable_const (1:ℝ)).add h1).const_mul _)
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_pow_le _ (norm_nonneg _) N

/-- polynomial growth of a polynomial function and its derivative -/
theorem poly_bound {m : ℕ} (Q : Poly m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ y : Space m,
      |evalPoly Q y| ≤ C * (1 + ‖y‖) ^ N ∧ ‖fderiv ℝ (evalPoly Q) y‖ ≤ C * (1 + ‖y‖) ^ N := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have e : evalPoly (MvPolynomial.C a : Poly m) = fun _ => a := by
      ext x; simp [evalPoly]
    refine ⟨|a|, abs_nonneg _, 0, fun y => ?_⟩
    rw [e]; simp
  | add p q hp hq =>
    obtain ⟨C1, hC1, N1, h1⟩ := hp
    obtain ⟨C2, hC2, N2, h2⟩ := hq
    have e : evalPoly (p + q) = fun x => evalPoly p x + evalPoly q x := by
      ext x; simp [evalPoly]
    refine ⟨C1 + C2, by positivity, max N1 N2, fun y => ?_⟩
    have hy : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ N1 ≤ (1 + ‖y‖) ^ max N1 N2 := pow_le_pow_right₀ hy (le_max_left _ _)
    have p2 : (1 + ‖y‖) ^ N2 ≤ (1 + ‖y‖) ^ max N1 N2 := pow_le_pow_right₀ hy (le_max_right _ _)
    have hdp := Dev.Calc.diff_evalPoly p
    have hdq := Dev.Calc.diff_evalPoly q
    have hf : fderiv ℝ (evalPoly (p + q)) y = fderiv ℝ (evalPoly p) y + fderiv ℝ (evalPoly q) y := by
      rw [e]; exact fderiv_add (hdp y) (hdq y)
    obtain ⟨a1, b1⟩ := h1 y
    obtain ⟨a2, b2⟩ := h2 y
    constructor
    · rw [e]
      calc |evalPoly p y + evalPoly q y| ≤ |evalPoly p y| + |evalPoly q y| := abs_add_le _ _
        _ ≤ C1 * (1 + ‖y‖) ^ N1 + C2 * (1 + ‖y‖) ^ N2 := add_le_add a1 a2
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left p1 hC1, mul_le_mul_of_nonneg_left p2 hC2]
    · rw [hf]
      calc ‖fderiv ℝ (evalPoly p) y + fderiv ℝ (evalPoly q) y‖
          ≤ ‖fderiv ℝ (evalPoly p) y‖ + ‖fderiv ℝ (evalPoly q) y‖ := norm_add_le _ _
        _ ≤ C1 * (1 + ‖y‖) ^ N1 + C2 * (1 + ‖y‖) ^ N2 := add_le_add b1 b2
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left p1 hC1, mul_le_mul_of_nonneg_left p2 hC2]
  | mul_X p i hp =>
    obtain ⟨C1, hC1, N1, h1⟩ := hp
    have e : evalPoly (p * MvPolynomial.X i) = fun x => evalPoly p x * x i := by
      ext x; simp [evalPoly]
    refine ⟨2 * C1, by positivity, N1 + 1, fun y => ?_⟩
    have hy : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hyi : |y i| ≤ ‖y‖ := by
      simpa using PiLp.norm_apply_le y i
    have hdp := Dev.Calc.diff_evalPoly p
    have hproj : Differentiable ℝ (fun x : Space m => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space m →L[ℝ] ℝ).differentiable
    have hpow : (1 + ‖y‖) ^ (N1 + 1) = (1 + ‖y‖) ^ N1 * (1 + ‖y‖) := pow_succ _ _
    have hP0 : 0 ≤ (1 + ‖y‖) ^ N1 := by positivity
    obtain ⟨a1, b1⟩ := h1 y
    have hnorm_proj : ‖fderiv ℝ (fun x : Space m => x i) y‖ ≤ 1 := by
      have : fderiv ℝ (fun x : Space m => x i) y = (EuclideanSpace.proj (𝕜 := ℝ) i : Space m →L[ℝ] ℝ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : Space m →L[ℝ] ℝ).fderiv
      rw [this]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simpa using PiLp.norm_apply_le v i
    constructor
    · rw [e]
      show |evalPoly p y * y i| ≤ _
      rw [abs_mul, hpow]
      have : |y i| ≤ 1 + ‖y‖ := by linarith
      calc |evalPoly p y| * |y i| ≤ (C1 * (1 + ‖y‖) ^ N1) * (1 + ‖y‖) :=
            mul_le_mul a1 this (abs_nonneg _) (by positivity)
        _ ≤ 2 * C1 * ((1 + ‖y‖) ^ N1 * (1 + ‖y‖)) := by
            have : 0 ≤ C1 * ((1 + ‖y‖) ^ N1 * (1 + ‖y‖)) := by positivity
            nlinarith
    · have hf : fderiv ℝ (evalPoly (p * MvPolynomial.X i)) y =
          evalPoly p y • fderiv ℝ (fun x : Space m => x i) y + y i • fderiv ℝ (evalPoly p) y := by
        rw [e]; exact fderiv_mul (hdp y) (hproj y)
      rw [hf, hpow]
      calc ‖evalPoly p y • fderiv ℝ (fun x : Space m => x i) y + y i • fderiv ℝ (evalPoly p) y‖
          ≤ ‖evalPoly p y • fderiv ℝ (fun x : Space m => x i) y‖ + ‖y i • fderiv ℝ (evalPoly p) y‖ :=
            norm_add_le _ _
        _ ≤ |evalPoly p y| * 1 + |y i| * ‖fderiv ℝ (evalPoly p) y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
        _ ≤ (C1 * (1 + ‖y‖) ^ N1) * 1 + (1 + ‖y‖) * (C1 * (1 + ‖y‖) ^ N1) := by
            have : |y i| ≤ 1 + ‖y‖ := by linarith
            gcongr
        _ ≤ 2 * C1 * ((1 + ‖y‖) ^ N1 * (1 + ‖y‖)) := by
            have : 0 ≤ C1 * ((1 + ‖y‖) ^ N1) := by positivity
            nlinarith [norm_nonneg y]

end GeoRobustLearn.Dev.Deriv
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Deriv

open GeoLipLearn.Agnostic GeoRobustLearn

theorem sigma_nonneg (s : ℝ) : 0 ≤ sigma s := Real.sqrt_nonneg _

theorem rho_pos' (s : ℝ) : 0 < rho s := Real.exp_pos _

theorem norm_probe_le {n : ℕ} (s : ℝ) (hs : 0 < s) (x w : Space n) :
    ‖probe s x w‖ ≤ rho s * ‖x‖ + sigma s * ‖w‖ := by
  unfold probe
  calc ‖rho s • x + sigma s • w‖ ≤ ‖rho s • x‖ + ‖sigma s • w‖ := norm_add_le _ _
    _ = rho s * ‖x‖ + sigma s * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (rho_pos' s).le,
        Real.norm_of_nonneg (sigma_nonneg s)]

/-- a polynomial-growth domination, uniform in `x ∈ ball z 1` -/
theorem dom_bound {n : ℕ} (s : ℝ) (hs : 0 < s) (z : Space n) (C : ℝ) (hC : 0 ≤ C) (N : ℕ)
    (x w : Space n) (hx : x ∈ Metric.ball z 1) :
    C * (1 + ‖probe s x w‖) ^ N ≤
      (C * (1 + rho s * (‖z‖ + 1) + sigma s) ^ N) * (1 + ‖w‖) ^ N := by
  have hxn : ‖x‖ ≤ ‖z‖ + 1 := by
    have := Metric.mem_ball.1 hx
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' x z
    linarith [norm_sub_rev x z]
  have h1 := norm_probe_le s hs x w
  have hρ := rho_pos' s
  have hσ := sigma_nonneg s
  have : 1 + ‖probe s x w‖ ≤ (1 + rho s * (‖z‖ + 1) + sigma s) * (1 + ‖w‖) := by
    nlinarith [norm_nonneg w, mul_nonneg hρ.le (norm_nonneg z), mul_nonneg (mul_nonneg hρ.le (norm_nonneg w)) (by positivity : (0:ℝ) ≤ ‖z‖ + 1),
      mul_le_mul_of_nonneg_left hxn hρ.le, norm_nonneg x, mul_nonneg hσ (norm_nonneg w)]
  calc C * (1 + ‖probe s x w‖) ^ N
      ≤ C * ((1 + rho s * (‖z‖ + 1) + sigma s) * (1 + ‖w‖)) ^ N := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

theorem hasFDerivAt_ou {n : ℕ} (Q : Poly n) (s : ℝ) (hs : 0 < s) (z : Space n) :
    HasFDerivAt (ou s (evalPoly Q))
      (rho s • ∫ w, fderiv ℝ (evalPoly Q) (probe s z w) ∂gaussian n) z := by
  obtain ⟨C, hC, N, hb⟩ := poly_bound Q
  have hF := Dev.Calc.diff_evalPoly Q
  have hFc : Continuous (evalPoly Q) := hF.continuous
  set B : ℝ := C * (1 + rho s * (‖z‖ + 1) + sigma s) ^ N with hB
  have hbound_int : Integrable (fun w : Space n => B * (1 + ‖w‖) ^ N) (gaussian n) :=
    (integrable_moment n N).const_mul B
  have hprobe_meas : ∀ x : Space n, Measurable (fun w : Space n => probe s x w) := by
    intro x; unfold probe; fun_prop
  have hρ := rho_pos' s
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gaussian n) (𝕜 := ℝ)
    (F := fun x w => evalPoly Q (probe s x w))
    (F' := fun x w => rho s • fderiv ℝ (evalPoly Q) (probe s x w))
    (x₀ := z) (s := Metric.ball z 1) (bound := fun w => B * (1 + ‖w‖) ^ N)
    (Metric.ball_mem_nhds z one_pos)
    (Filter.Eventually.of_forall fun x => (hFc.comp (by unfold probe; fun_prop)).aestronglyMeasurable)
    (by
      refine hbound_int.mono' (hFc.comp (by unfold probe; fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      exact le_trans (hb _).1 (dom_bound s hs z C hC N z w (Metric.mem_ball_self one_pos)))
    ((((measurable_fderiv ℝ (evalPoly Q)).comp (hprobe_meas z)).const_smul (rho s)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w x hx => by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      calc rho s * ‖fderiv ℝ (evalPoly Q) (probe s x w)‖
          ≤ 1 * (C * (1 + ‖probe s x w‖) ^ N) := by
            apply mul_le_mul _ (hb _).2 (norm_nonneg _) zero_le_one
            unfold rho; rw [Real.exp_le_one_iff]; linarith
        _ ≤ _ := by rw [one_mul]; exact dom_bound s hs z C hC N x w hx)
    hbound_int
    (Filter.Eventually.of_forall fun w x _ => by
      have h1 : HasFDerivAt (fun x : Space n => probe s x w) (rho s • ContinuousLinearMap.id ℝ (Space n)) x := by
        unfold probe
        exact ((hasFDerivAt_id x).const_smul (rho s)).add_const (sigma s • w)
      have h2 := (hF (probe s x w)).hasFDerivAt.comp x h1
      exact h2.congr_fderiv (by ext v; simp))
  rw [integral_smul] at key
  exact key

end GeoRobustLearn.Dev.Deriv
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Deriv

open GeoLipLearn.Agnostic GeoRobustLearn

/-- Jensen for the Euclidean norm of an integral of a vector of integrable functions. -/
theorem norm_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {d : ℕ} (g : Fin d → α → ℝ) (hg : ∀ i, Integrable (g i) μ)
    (hX : Integrable (fun w => Real.sqrt (∑ i, g i w ^ 2)) μ) :
    Real.sqrt (∑ i, (∫ w, g i w ∂μ) ^ 2) ≤ ∫ w, Real.sqrt (∑ i, g i w ^ 2) ∂μ := by
  set m : Fin d → ℝ := fun i => ∫ w, g i w ∂μ with hm
  set M := Real.sqrt (∑ i, m i ^ 2) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  rcases hM0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact integral_nonneg fun w => Real.sqrt_nonneg _
  · have hMsq : M ^ 2 = ∑ i, m i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have h1 : M = ∫ w, ∑ i, (m i / M) * g i w ∂μ := by
      rw [integral_finset_sum _ (fun i _ => (hg i).const_mul _)]
      simp_rw [integral_const_mul]
      have : ∑ i, m i / M * m i = M := by
        have : ∑ i, m i / M * m i = (∑ i, m i ^ 2) / M := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [this, ← hMsq]; field_simp
      exact this.symm
    rw [h1]
    refine integral_mono ?_ hX fun w => ?_
    · exact integrable_finset_sum _ fun i _ => (hg i).const_mul _
    · have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => m i / M) (fun i => g i w)
      have hone : Real.sqrt (∑ i, (m i / M) ^ 2) = 1 := by
        have : ∑ i, (m i / M) ^ 2 = 1 := by
          simp_rw [div_pow]; rw [← Finset.sum_div, ← hMsq]; field_simp
        rw [this, Real.sqrt_one]
      rw [hone, one_mul] at this
      exact this

theorem integrable_fderiv_probe {n : ℕ} (Q : Poly n) (s : ℝ) (hs : 0 < s) (z : Space n) :
    Integrable (fun w : Space n => fderiv ℝ (evalPoly Q) (probe s z w)) (gaussian n) := by
  obtain ⟨C, hC, N, hb⟩ := poly_bound Q
  have hmeas : Measurable (fun w : Space n => fderiv ℝ (evalPoly Q) (probe s z w)) :=
    (measurable_fderiv ℝ (evalPoly Q)).comp (by unfold probe; fun_prop)
  refine ((integrable_moment n N).const_mul (C * (1 + rho s * (‖z‖ + 1) + sigma s) ^ N)).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  exact le_trans (hb _).2 (dom_bound s hs z C hC N z w (Metric.mem_ball_self one_pos))

end GeoRobustLearn.Dev.Deriv

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem chk_proposition_5_4 (d : ℕ) (hd : 1 ≤ d) (Q : GeoLipLearn.Agnostic.Poly (d+1))
    (s : ℝ)
    (hs : 0 < s) (z : Space (d+1)) :
    ENNReal.ofReal (certDefect (ou s (evalPoly Q)) z) ≤ ouLin s (certDefect (evalPoly Q)) z := by
  set F := evalPoly Q with hF
  set L : Space (d+1) → (Space (d+1) →L[ℝ] ℝ) := fun w => fderiv ℝ F (probe s z w) with hL
  have hLint : Integrable L (gaussian (d+1)) := Dev.Deriv.integrable_fderiv_probe Q s hs z
  have hLmeas : Measurable L :=
    (measurable_fderiv ℝ F).comp (by unfold probe; fun_prop)
  have hfd : fderiv ℝ (ou s F) z = rho s • ∫ w, L w ∂gaussian (d+1) :=
    (Dev.Deriv.hasFDerivAt_ou Q s hs z).fderiv
  set g : Fin d → Space (d+1) → ℝ := fun i w => L w (EuclideanSpace.single i.castSucc (1:ℝ)) with hg
  set a : Space (d+1) → ℝ := fun w => L w (EuclideanSpace.single (Fin.last d) (1:ℝ)) with ha
  have hgi : ∀ i, Integrable (g i) (gaussian (d+1)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i.castSucc (1:ℝ))).integrable_comp hLint
  have hai : Integrable a (gaussian (d+1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (Fin.last d) (1:ℝ))).integrable_comp hLint
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i.castSucc (1:ℝ))).continuous.measurable.comp hLmeas
  have ham : Measurable a :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (Fin.last d) (1:ℝ))).continuous.measurable.comp hLmeas
  set gX : Space (d+1) → ℝ := fun w => Real.sqrt (∑ i, g i w ^ 2) with hgX
  have hgXm : Measurable gX :=
    (Finset.measurable_sum _ fun i _ => (hgm i).pow_const 2).sqrt
  have hgXint : Integrable gX (gaussian (d+1)) := by
    refine (hLint.norm.const_mul (d : ℝ)).mono' hgXm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hi : ∀ i, |g i w| ≤ ‖L w‖ := fun i => by
      have := (L w).le_opNorm (EuclideanSpace.single i.castSucc (1:ℝ))
      simpa using this
    have h2 : ∑ i, g i w ^ 2 ≤ (d : ℝ) * ‖L w‖ ^ 2 := by
      calc ∑ i, g i w ^ 2 ≤ ∑ _i : Fin d, ‖L w‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
        _ = (d : ℝ) * ‖L w‖ ^ 2 := by simp
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have hd1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    calc ∑ i, g i w ^ 2 ≤ (d : ℝ) * ‖L w‖ ^ 2 := h2
      _ ≤ (d : ℝ) ^ 2 * ‖L w‖ ^ 2 := by gcongr
      _ = ((d : ℝ) * ‖L w‖) ^ 2 := by ring
  set c : Space (d+1) → ℝ := fun w => certDefect F (probe s z w) with hc
  have hcdef : ∀ w, c w = max 0 (gX w - a w) := fun w => rfl
  have hcm : Measurable c := by
    show Measurable (fun w => max 0 (gX w - a w))
    exact (measurable_const.max (hgXm.sub ham))
  have hcint : Integrable c (gaussian (d+1)) := by
    refine (hgXint.sub hai).norm.mono' hcm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    show ‖max 0 (gX w - a w)‖ ≤ ‖gX w - a w‖
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    simp only [Real.norm_eq_abs]
    rcases le_total 0 (gX w - a w) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]
    · rw [max_eq_left h]; exact abs_nonneg _
  have hc0 : ∀ w, 0 ≤ c w := fun w => le_max_left _ _
  have hρ1 : rho s ≤ 1 := by unfold rho; rw [Real.exp_le_one_iff]; linarith
  have hρ0 := Dev.Deriv.rho_pos' s
  -- the derivative of ou s F at z, coordinatewise
  have hdi : ∀ v : Space (d+1), fderiv ℝ (ou s F) z v = rho s * ∫ w, L w v ∂gaussian (d+1) := by
    intro v
    rw [hfd, ContinuousLinearMap.smul_apply, ContinuousLinearMap.integral_apply hLint]
    rfl
  have hgrad : gradXNorm (ou s F) z =
      rho s * Real.sqrt (∑ i, (∫ w, g i w ∂gaussian (d+1)) ^ 2) := by
    unfold gradXNorm
    simp_rw [hdi]
    rw [show (∑ i : Fin d, (rho s * ∫ w, L w (EuclideanSpace.single i.castSucc (1:ℝ)) ∂gaussian (d+1)) ^ 2)
        = rho s ^ 2 * ∑ i, (∫ w, g i w ∂gaussian (d+1)) ^ 2 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_pow]]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ0.le]
  have hoff : offsetDeriv (ou s F) z = rho s * ∫ w, a w ∂gaussian (d+1) := hdi _
  have hjensen := Dev.Deriv.norm_integral_le (gaussian (d+1)) g hgi hgXint
  have hint_c : (∫ w, gX w ∂gaussian (d+1)) - ∫ w, a w ∂gaussian (d+1) ≤ ∫ w, c w ∂gaussian (d+1) := by
    rw [← integral_sub hgXint hai]
    exact integral_mono (hgXint.sub hai) hcint fun w => le_max_right _ _
  have hint0 : 0 ≤ ∫ w, c w ∂gaussian (d+1) := integral_nonneg hc0
  have hreal : certDefect (ou s F) z ≤ ∫ w, c w ∂gaussian (d+1) := by
    unfold certDefect
    rw [hgrad, hoff]
    refine max_le hint0 ?_
    calc rho s * Real.sqrt (∑ i, (∫ w, g i w ∂gaussian (d+1)) ^ 2) - rho s * ∫ w, a w ∂gaussian (d+1)
        = rho s * (Real.sqrt (∑ i, (∫ w, g i w ∂gaussian (d+1)) ^ 2) - ∫ w, a w ∂gaussian (d+1)) := by ring
      _ ≤ ∫ w, c w ∂gaussian (d+1) := by
          set x := Real.sqrt (∑ i, (∫ w, g i w ∂gaussian (d+1)) ^ 2) - ∫ w, a w ∂gaussian (d+1)
          have hx : x ≤ ∫ w, c w ∂gaussian (d+1) := by linarith
          by_cases h0 : 0 ≤ x
          · nlinarith
          · push_neg at h0; nlinarith
  show ENNReal.ofReal (certDefect (ou s F) z) ≤ ∫⁻ w, ENNReal.ofReal (c w) ∂gaussian (d+1)
  rw [← ofReal_integral_eq_lintegral_ofReal hcint (Filter.Eventually.of_forall hc0)]
  exact ENNReal.ofReal_le_ofReal hreal

end GeoRobustLearn
end

theorem solution : type_of% @GeoRobustLearn.chk_proposition_5_4 := @GeoRobustLearn.chk_proposition_5_4
