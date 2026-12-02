-- Prove2me | solution 1 for GeoRobustLearn.proposition_5_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:30:42.649011+00:00
-- url     : https://prove2.me/submissions/b696022c-e399-42aa-bc3c-e7e67faefa31

import Definitions.hex_c0.hex_20.Def_GeoRobustLearn_OffsetLift
import Definitions.hex_fc.hex_d2.Def_GeoRobustLearn_CertDefect
import Theorems.hex_60.hex_94.Thm_GeoRobustLearn_proposition_5_4

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn.Dev.Calc

open GeoLipLearn.Agnostic GeoRobustLearn

theorem lift_add {d : ℕ} (x y : Space d) (a b : ℝ) : lift (x + y) (a + b) = lift x a + lift y b := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

theorem lift_smul {d : ℕ} (t : ℝ) (x : Space d) (a : ℝ) : lift (t • x) (t * a) = t • lift x a := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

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

end GeoRobustLearn
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Harnack

end GeoRobustLearn.Dev.Harnack
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Harnack

open GeoLipLearn.Agnostic GeoRobustLearn

end GeoRobustLearn.Dev.Harnack
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem Dev.Harnack.sigma_pos {s : ℝ} (hs : 0 < s) : 0 < sigma s := by
  unfold sigma
  apply Real.sqrt_pos.2
  have : Real.exp (-2 * s) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  linarith

end GeoRobustLearn
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.P55

open GeoLipLearn.Agnostic GeoRobustLearn

theorem norm_sq_lift {d : ℕ} (w : Space d) (a : ℝ) : ‖lift w a‖ ^ 2 = ‖w‖ ^ 2 + a ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity), Fin.sum_univ_castSucc]
  simp [lift, Fin.snoc]

theorem measurable_certDefect {n : ℕ} (F : Space (n+1) → ℝ) : Measurable (certDefect F) := by
  have h1 : ∀ v : Space (n+1), Measurable (fun z : Space (n+1) => fderiv ℝ F z v) := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ F)
  unfold certDefect gradXNorm offsetDeriv
  exact measurable_const.max
    ((Finset.measurable_sum _ fun i _ => (h1 _).pow_const 2).sqrt.sub (h1 _))

end GeoRobustLearn.Dev.P55
end

section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Gauss

open GeoLipLearn.Agnostic GeoRobustLearn

theorem charFun_gaussian_smul {n : ℕ} (c : ℝ) (t : Space n) :
    ∫ x, cexp (inner ℝ x (c • t) * I) ∂gaussian n = cexp (-(c ^ 2 * ‖t‖ ^ 2) / 2) := by
  have := charFun_stdGaussian (E := Space n) (c • t)
  rw [charFun_apply] at this
  rw [show gaussian n = stdGaussian (Space n) from rfl, this, norm_smul, Real.norm_eq_abs]
  congr 1
  have : ((|c| : ℝ) : ℂ) ^ 2 = (c : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast
  rw [mul_pow, this]

theorem ou_invariant (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ((gaussian n).prod (gaussian n)).map (fun p : Space n × Space n => rho s • p.1 + sigma s • p.2) =
      gaussian n := by
  have hmeas : Measurable (fun p : Space n × Space n => rho s • p.1 + sigma s • p.2) := by fun_prop
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have h1 : ∀ p : Space n × Space n,
      cexp (inner ℝ (rho s • p.1 + sigma s • p.2) t * I) =
        cexp (inner ℝ p.1 (rho s • t) * I) * cexp (inner ℝ p.2 (sigma s • t) * I) := by
    intro p
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    congr 1; push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (fun x : Space n => cexp (inner ℝ x (rho s • t) * I))
    (fun x : Space n => cexp (inner ℝ x (sigma s • t) * I)), charFun_gaussian_smul, charFun_gaussian_smul,
    ← Complex.exp_add]
  have hρσ : rho s ^ 2 + sigma s ^ 2 = 1 := by
    have e : rho s ^ 2 = Real.exp (-2 * s) := by
      unfold rho; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : sigma s ^ 2 = 1 - Real.exp (-2 * s) := by
      unfold sigma
      apply Real.sq_sqrt
      have : Real.exp (-2 * s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      linarith
    rw [e, e2]; ring
  rw [show gaussian n = stdGaussian (Space n) from rfl, charFun_stdGaussian]
  congr 1
  push_cast
  have : (rho s : ℂ) ^ 2 + (sigma s : ℂ) ^ 2 = 1 := by exact_mod_cast hρσ
  linear_combination (-(‖t‖:ℂ) ^ 2 / 2) * this

theorem inner_lift {d : ℕ} (x : Space d) (a : ℝ) (t : Space (d+1)) :
    inner ℝ (lift x a) t = inner ℝ x (spatial t) + a * t (Fin.last d) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, lift, spatial, Fin.snoc]
  simp [mul_comm]

theorem norm_sq_split {d : ℕ} (t : Space (d+1)) :
    ‖t‖ ^ 2 = ‖spatial t‖ ^ 2 + (t (Fin.last d)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity), Fin.sum_univ_castSucc]
  simp [spatial]

theorem gaussian_succ (d : ℕ) :
    ((gaussian d).prod (gaussianReal 0 1)).map (fun p : Space d × ℝ => lift p.1 p.2) =
      gaussian (d+1) := by
  have hmeas : Measurable (fun p : Space d × ℝ => lift p.1 p.2) := by
    unfold lift
    have : Measurable (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ)) := by
      refine measurable_pi_lambda _ fun j => ?_
      induction j using Fin.lastCases with
      | last => simpa [Fin.snoc] using measurable_snd
      | cast i =>
        have h : Measurable (fun x : Space d => x.ofLp i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i : Space d →L[ℝ] ℝ).continuous.measurable
        have h2 := h.comp (measurable_fst : Measurable (fun p : Space d × ℝ => p.1))
        have e : (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ) i.castSucc)
            = ((fun x : Space d => x.ofLp i) ∘ Prod.fst) := by
          funext p; simp [Fin.snoc]
        rw [e]; exact h2
    exact (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).measurable.comp this
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have h1 : ∀ p : Space d × ℝ,
      cexp (inner ℝ (lift p.1 p.2) t * I) =
        cexp (inner ℝ p.1 (spatial t) * I) * cexp ((p.2 * t (Fin.last d) : ℝ) * I) := by
    intro p
    rw [← Complex.exp_add, inner_lift]
    congr 1; push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (fun x : Space d => cexp (inner ℝ x (spatial t) * I))
    (fun a : ℝ => cexp ((a * t (Fin.last d) : ℝ) * I))]
  have e1 := charFun_gaussian_smul (n := d) 1 (spatial t)
  rw [one_smul] at e1
  have e2 := charFun_gaussianReal (μ := 0) (v := 1) (t (Fin.last d))
  rw [charFun_apply_real] at e2
  have e3 : ∫ a : ℝ, cexp (↑(a * t (Fin.last d)) * I) ∂gaussianReal 0 1 =
      cexp (-(t (Fin.last d) : ℂ) ^ 2 / 2) := by
    rw [show (fun a : ℝ => cexp (↑(a * t (Fin.last d)) * I)) = fun a : ℝ => cexp (↑(t (Fin.last d)) * ↑a * I) by
      funext a; push_cast; ring_nf] 
    rw [e2]; push_cast; ring_nf
  rw [e1, e3, show gaussian (d+1) = stdGaussian (Space (d+1)) from rfl, charFun_stdGaussian]
  have hn := norm_sq_split t
  have hnc : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖spatial t‖ : ℝ) : ℂ) ^ 2 + ((t (Fin.last d) : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hn
  rw [← Complex.exp_add]
  congr 1
  rw [hnc]
  push_cast
  ring

end GeoRobustLearn.Dev.Gauss
end

section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Gauss

open GeoLipLearn.Agnostic GeoRobustLearn

theorem rho_sq_add_sigma_sq {s : ℝ} (hs : 0 < s) : rho s ^ 2 + sigma s ^ 2 = 1 := by
  have e : rho s ^ 2 = Real.exp (-2 * s) := by
    unfold rho; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : sigma s ^ 2 = 1 - Real.exp (-2 * s) := by
    unfold sigma
    apply Real.sq_sqrt
    have : Real.exp (-2 * s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  rw [e, e2]; ring

theorem pdf_ratio {s : ℝ} (hs : 0 < s) (a t : ℝ) :
    gaussianPDF (rho s * a) (NNReal.mk (sigma s ^ 2) (sq_nonneg _)) t ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) * gaussianPDF 0 1 t := by
  have hσ : 0 < sigma s := Dev.Harnack.sigma_pos hs
  have hρσ := rho_sq_add_sigma_sq hs
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [NNReal.coe_mk, NNReal.coe_one, mul_one]
  have h2 : Real.sqrt (2 * Real.pi * sigma s ^ 2) = sigma s * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi * sigma s ^ 2 = sigma s ^ 2 * (2 * Real.pi) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hσ.le]
  rw [h2]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have key : Real.exp (-(t - rho s * a) ^ 2 / (2 * sigma s ^ 2)) ≤
      Real.exp (a ^ 2 / 2) * Real.exp (-(t - 0) ^ 2 / (2 * 1)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    · nlinarith [sq_nonneg (rho s * t - a), sq_nonneg (sigma s), mul_nonneg (sq_nonneg (sigma s)) (sq_nonneg (rho s * t - a))]
  calc ((sigma s * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t - rho s * a) ^ 2 / (2 * sigma s ^ 2)))
      ≤ (sigma s * Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a ^ 2 / 2) * Real.exp (-(t - 0) ^ 2 / (2 * 1))) := by
        gcongr
    _ = _ := by field_simp

theorem lintegral_shift_scale_le {s : ℝ} (hs : 0 < s) (a : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ b, g (rho s * a + sigma s * b) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) * ∫⁻ c, g c ∂gaussianReal 0 1 := by
  have hσ : 0 < sigma s := Dev.Harnack.sigma_pos hs
  have hmap : (gaussianReal 0 1).map (fun b => rho s * a + sigma s * b) =
      gaussianReal (rho s * a) (NNReal.mk (sigma s ^ 2) (sq_nonneg _)) := by
    have e : (fun b : ℝ => rho s * a + sigma s * b) = (fun x => x + rho s * a) ∘ (fun b => sigma s * b) := by
      funext b; simp [add_comm]
    rw [e, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    simp
  have hne : (NNReal.mk (sigma s ^ 2) (sq_nonneg _)) ≠ 0 := by
    intro h
    have : sigma s ^ 2 = 0 := by simpa using congrArg NNReal.toReal h
    exact hσ.ne' (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  have hf : Measurable (fun b : ℝ => rho s * a + sigma s * b) := by fun_prop
  rw [← lintegral_map hg hf, hmap,
    gaussianReal_of_var_ne_zero _ hne, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg,
    ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hg)]
  refine lintegral_mono fun t => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  exact mul_le_mul_left (pdf_ratio hs a t) _

end GeoRobustLearn.Dev.Gauss
end

section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Gauss

open GeoLipLearn.Agnostic GeoRobustLearn

theorem measurable_lift (d : ℕ) : Measurable (fun p : Space d × ℝ => lift p.1 p.2) := by
  unfold lift
  have : Measurable (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ)) := by
    refine measurable_pi_lambda _ fun j => ?_
    induction j using Fin.lastCases with
    | last => simpa [Fin.snoc] using measurable_snd
    | cast i =>
      have h : Measurable (fun x : Space d => x.ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : Space d →L[ℝ] ℝ).continuous.measurable
      have h2 := h.comp (measurable_fst : Measurable (fun p : Space d × ℝ => p.1))
      have e : (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ) i.castSucc)
          = ((fun x : Space d => x.ofLp i) ∘ Prod.fst) := by
        funext p; simp [Fin.snoc]
      rw [e]; exact h2
  exact (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).measurable.comp this

theorem probe_lift {d : ℕ} (s : ℝ) (x z : Space d) (a b : ℝ) :
    probe s (lift x a) (lift z b) = lift (probe s x z) (rho s * a + sigma s * b) := by
  unfold probe
  rw [Dev.Calc.lift_add, Dev.Calc.lift_smul, Dev.Calc.lift_smul]

theorem measurable_probe {n : ℕ} (s : ℝ) : Measurable (fun p : Space n × Space n => probe s p.1 p.2) := by
  unfold probe; fun_prop

/-- Averaging over the starting point `x` of the noise operator applied at `(x, a)`. -/
theorem lintegral_ouE_le {d : ℕ} {s : ℝ} (hs : 0 < s) (a : ℝ) (h : Space (d+1) → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ x, ∫⁻ w, h (probe s (lift x a) w) ∂gaussian (d+1) ∂gaussian d ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) * ∫⁻ w, h w ∂gaussian (d+1) := by
  set κ := ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) with hκ
  set H : Space d → ℝ → ℝ≥0∞ := fun y c => h (lift y c) with hH
  have hHm : Measurable (fun p : Space d × ℝ => H p.1 p.2) := hh.comp (measurable_lift d)
  set K : Space d → ℝ≥0∞ := fun y => ∫⁻ c, H y c ∂gaussianReal 0 1 with hK
  have hKm : Measurable K := hHm.lintegral_prod_right'
  have step1 : ∀ x : Space d, ∫⁻ w, h (probe s (lift x a) w) ∂gaussian (d+1) =
      ∫⁻ z, ∫⁻ b, H (probe s x z) (rho s * a + sigma s * b) ∂gaussianReal 0 1 ∂gaussian d := by
    intro x
    have hfm : Measurable (fun w : Space (d+1) => h (probe s (lift x a) w)) := by
      refine hh.comp ?_
      unfold probe
      fun_prop
    rw [← gaussian_succ d, lintegral_map hfm (measurable_lift d)]
    have hm2 : Measurable (fun p : Space d × ℝ => h (probe s (lift x a) (lift p.1 p.2))) :=
      hfm.comp (measurable_lift d)
    rw [lintegral_prod _ hm2.aemeasurable]
    simp_rw [probe_lift]
    rfl
  simp_rw [step1]
  calc ∫⁻ x, ∫⁻ z, ∫⁻ b, H (probe s x z) (rho s * a + sigma s * b) ∂gaussianReal 0 1 ∂gaussian d ∂gaussian d
      ≤ ∫⁻ x, ∫⁻ z, κ * K (probe s x z) ∂gaussian d ∂gaussian d := by
        refine lintegral_mono fun x => lintegral_mono fun z => ?_
        exact lintegral_shift_scale_le hs a (H (probe s x z)) (hHm.comp (measurable_const.prodMk measurable_id))
    _ = κ * ∫⁻ p, K (probe s p.1 p.2) ∂(gaussian d).prod (gaussian d) := by
        have hc : κ ≠ ⊤ := by simp [hκ]
        rw [← lintegral_const_mul' _ _ hc]
        exact (lintegral_prod (μ := gaussian d) (ν := gaussian d)
          (fun p : Space d × Space d => κ * K (probe s p.1 p.2))
          (((hKm.comp (measurable_probe s)).const_mul κ).aemeasurable)).symm
    _ = κ * ∫⁻ y, K y ∂gaussian d := by
        congr 1
        conv_rhs => rw [← ou_invariant d s hs]
        exact (lintegral_map hKm (measurable_probe s)).symm
    _ = κ * ∫⁻ w, h w ∂gaussian (d+1) := by
        congr 1
        rw [← gaussian_succ d, lintegral_map hh (measurable_lift d), lintegral_prod _ hHm.aemeasurable]

end GeoRobustLearn.Dev.Gauss
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.A

open GeoLipLearn.Agnostic GeoRobustLearn

theorem dom_bound' {n : ℕ} (s : ℝ) (hs : 0 < s) (z : Space n) (C : ℝ) (hC : 0 ≤ C) (N : ℕ)
    (x w : Space n) (hxn : ‖x‖ ≤ ‖z‖ + 1) :
    C * (1 + ‖probe s x w‖) ^ N ≤
      (C * (1 + rho s * (‖z‖ + 1) + sigma s) ^ N) * (1 + ‖w‖) ^ N := by
  have h1 := Dev.Deriv.norm_probe_le s hs x w
  have hρ := Dev.Deriv.rho_pos' s
  have hσ := Dev.Deriv.sigma_nonneg s
  have : 1 + ‖probe s x w‖ ≤ (1 + rho s * (‖z‖ + 1) + sigma s) * (1 + ‖w‖) := by
    nlinarith [norm_nonneg w, mul_nonneg hρ.le (norm_nonneg z), mul_nonneg (mul_nonneg hρ.le (norm_nonneg w)) (by positivity : (0:ℝ) ≤ ‖z‖ + 1),
      mul_le_mul_of_nonneg_left hxn hρ.le, norm_nonneg x, mul_nonneg hσ (norm_nonneg w)]
  calc C * (1 + ‖probe s x w‖) ^ N
      ≤ C * ((1 + rho s * (‖z‖ + 1) + sigma s) * (1 + ‖w‖)) ^ N := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

theorem fderiv_ou_bound {n : ℕ} (Q : Poly n) (s : ℝ) (hs : 0 < s) (z0 : Space n) :
    ∃ Bd : ℝ, ∀ z : Space n, ‖z‖ ≤ ‖z0‖ + 1 → ‖fderiv ℝ (ou s (evalPoly Q)) z‖ ≤ Bd := by
  obtain ⟨C, hC, N, hb⟩ := Dev.Deriv.poly_bound Q
  set B : ℝ := C * (1 + rho s * (‖z0‖ + 1) + sigma s) ^ N with hB
  refine ⟨∫ w, B * (1 + ‖w‖) ^ N ∂gaussian n, fun z hz => ?_⟩
  rw [(Dev.Deriv.hasFDerivAt_ou Q s hs z).fderiv, norm_smul,
    Real.norm_of_nonneg (Dev.Deriv.rho_pos' s).le]
  have hρ1 : rho s ≤ 1 := by unfold rho; rw [Real.exp_le_one_iff]; linarith
  calc rho s * ‖∫ w, fderiv ℝ (evalPoly Q) (probe s z w) ∂gaussian n‖
      ≤ 1 * ∫ w, ‖fderiv ℝ (evalPoly Q) (probe s z w)‖ ∂gaussian n := by
        apply mul_le_mul hρ1 (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
    _ = ∫ w, ‖fderiv ℝ (evalPoly Q) (probe s z w)‖ ∂gaussian n := one_mul _
    _ ≤ ∫ w, B * (1 + ‖w‖) ^ N ∂gaussian n := by
        apply integral_mono
        · exact (Dev.Deriv.integrable_fderiv_probe Q s hs z).norm
        · exact (Dev.Deriv.integrable_moment n N).const_mul B
        · intro w
          exact le_trans (hb _).2 (dom_bound' s hs z0 C hC N z w hz)

theorem hasDerivAt_lift {d : ℕ} (x : Space d) (a : ℝ) :
    HasDerivAt (fun a : ℝ => lift x a) (EuclideanSpace.single (Fin.last d) (1:ℝ)) a := by
  have e : ∀ a : ℝ, lift x a = lift x 0 + a • EuclideanSpace.single (Fin.last d) (1:ℝ) := by
    intro a
    have h1 := Dev.Calc.lift_add x ((a:ℝ) • (0 : Space d)) 0 (a * 1)
    have h2 := Dev.Calc.lift_smul a (0 : Space d) 1
    have h3 : lift (0 : Space d) 1 = EuclideanSpace.single (Fin.last d) (1:ℝ) := by
      ext j
      induction j using Fin.lastCases with
      | last => simp [lift, Fin.snoc]
      | cast i => simp [lift, Fin.snoc, PiLp.single_apply, Fin.castSucc_ne_last]
    rw [smul_zero, add_zero, zero_add, mul_one] at h1
    rw [smul_zero, mul_one] at h2
    rw [h1, h2, h3]
  have hf : (fun a : ℝ => lift x a) =
      fun a : ℝ => lift x 0 + a • EuclideanSpace.single (Fin.last d) (1:ℝ) := funext e
  rw [hf]
  simpa using ((hasDerivAt_id a).smul_const (EuclideanSpace.single (Fin.last d) (1:ℝ))).const_add (lift x 0)

theorem norm_lift_le {d : ℕ} (x : Space d) (a : ℝ) (ha : |a| ≤ 1) :
    ‖lift x a‖ ≤ ‖lift x 0‖ + 1 := by
  have h1 := Dev.P55.norm_sq_lift x a
  have h0 := Dev.P55.norm_sq_lift x 0
  have : ‖lift x a‖ ^ 2 ≤ (‖lift x 0‖ + 1) ^ 2 := by
    rw [h1]; rw [zero_pow two_ne_zero, add_zero] at h0
    have : a ^ 2 ≤ 1 := by
      have := sq_abs a
      nlinarith [abs_nonneg a]
    nlinarith [norm_nonneg (lift x 0), norm_nonneg x]
  exact abs_le_of_sq_le_sq' this (by positivity) |>.2

/-- the FTC lower bound: the signed width is at least minus the integral of the defect -/
theorem neg_W_le {d : ℕ} (hd : 1 ≤ d) (Q : GeoLipLearn.Agnostic.Poly (d+1)) (s : ℝ) (hs : 0 < s) (x : Space d)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IntervalIntegrable (fun a => certDefect (ou s (evalPoly Q)) (lift x a)) MeasureTheory.volume (-r) r ∧
    -(ou s (evalPoly Q) (lift x r) - ou s (evalPoly Q) (lift x (-r))) ≤
      ∫ a in (-r)..r, certDefect (ou s (evalPoly Q)) (lift x a) := by
  set G := ou s (evalPoly Q) with hG
  have hGd : Differentiable ℝ G := fun z => (Dev.Deriv.hasFDerivAt_ou Q s hs z).differentiableAt
  obtain ⟨Bd, hBd⟩ := fderiv_ou_bound Q s hs (lift x 0)
  have hbd : ∀ a : ℝ, |a| ≤ 1 → ‖fderiv ℝ G (lift x a)‖ ≤ Bd := fun a ha =>
    hBd _ (norm_lift_le x a ha)
  have hBd0 : 0 ≤ Bd := le_trans (norm_nonneg _) (hbd 0 (by simp))
  have hlm : Measurable (fun a : ℝ => lift x a) :=
    (Dev.Gauss.measurable_lift d).comp (measurable_const.prodMk measurable_id)
  have hDm : ∀ v : Space (d+1), Measurable (fun a : ℝ => fderiv ℝ G (lift x a) v) := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp ((measurable_fderiv ℝ G).comp hlm)
  have hDb : ∀ (v : Space (d+1)), ‖v‖ ≤ 1 → ∀ a : ℝ, |a| ≤ 1 → ‖fderiv ℝ G (lift x a) v‖ ≤ Bd :=
    fun v hv a ha => le_trans ((fderiv ℝ G (lift x a)).le_opNorm v)
      (by nlinarith [norm_nonneg (fderiv ℝ G (lift x a)), hbd a ha, norm_nonneg v])
  have hIcc : ∀ a ∈ Set.uIcc (-r) r, |a| ≤ 1 := fun a ha => by
    rw [Set.uIcc_of_le (by linarith)] at ha
    exact abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hint_of_bdd : ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ a ∈ Set.uIcc (-r) r, |f a| ≤ M) →
      IntervalIntegrable f MeasureTheory.volume (-r) r := by
    intro f M hfm hfb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Measure.integrableOn_of_bounded (M := M) (by simp) hfm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Real.norm_eq_abs]
    exact hfb a (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨ha.1.le, ha.2⟩)
  set e := EuclideanSpace.single (Fin.last d) (1:ℝ) with he
  have hen : ‖e‖ ≤ 1 := by simp [he]
  -- the derivative in the offset
  have hder : ∀ a : ℝ, HasDerivAt (fun a : ℝ => G (lift x a)) (fderiv ℝ G (lift x a) e) a := by
    intro a
    exact (hGd (lift x a)).hasFDerivAt.comp_hasDerivAt a (hasDerivAt_lift x a)
  have hDint : IntervalIntegrable (fun a => fderiv ℝ G (lift x a) e) MeasureTheory.volume (-r) r :=
    hint_of_bdd _ Bd (hDm e) (fun a ha => by
      rw [← Real.norm_eq_abs]; exact hDb e hen a (hIcc a ha))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hder a) hDint
  -- the defect is measurable and bounded
  have hcm : Measurable (fun a : ℝ => certDefect G (lift x a)) := by
    unfold certDefect gradXNorm offsetDeriv
    exact measurable_const.max
      ((Finset.measurable_sum _ fun i _ => (hDm _).pow_const 2).sqrt.sub (hDm _))
  have hcb : ∀ a ∈ Set.uIcc (-r) r, |certDefect G (lift x a)| ≤ (d + 1) * Bd := by
    intro a ha
    have ha1 := hIcc a ha
    have hg : gradXNorm G (lift x a) ≤ d * Bd := by
      unfold gradXNorm
      apply Real.sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      calc ∑ i : Fin d, (fderiv ℝ G (lift x a) (EuclideanSpace.single i.castSucc 1)) ^ 2
          ≤ ∑ _i : Fin d, Bd ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by
              rw [← Real.norm_eq_abs]; exact hDb _ (by simp) a ha1) 2
        _ = d * Bd ^ 2 := by simp
        _ ≤ (d * Bd) ^ 2 := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            nlinarith [sq_nonneg Bd, mul_nonneg (sub_nonneg.2 this) (sq_nonneg Bd), Nat.cast_nonneg (α := ℝ) d]
    have hoff : |offsetDeriv G (lift x a)| ≤ Bd := by
      unfold offsetDeriv
      rw [← Real.norm_eq_abs]; exact hDb e hen a ha1
    have hg0 : 0 ≤ gradXNorm G (lift x a) := Real.sqrt_nonneg _
    unfold certDefect
    rw [abs_of_nonneg (le_max_left _ _)]
    apply max_le (by positivity)
    have := neg_abs_le (offsetDeriv G (lift x a))
    have h2 : -offsetDeriv G (lift x a) ≤ Bd := by linarith [neg_abs_le (offsetDeriv G (lift x a)), abs_nonneg (offsetDeriv G (lift x a))]
    nlinarith [hg, h2, (by exact_mod_cast hd : (1:ℝ) ≤ d)]
  have hcint := hint_of_bdd _ _ hcm hcb
  refine ⟨hcint, ?_⟩
  have hmono : ∫ a in (-r)..r, -certDefect G (lift x a) ≤ ∫ a in (-r)..r, fderiv ℝ G (lift x a) e := by
    apply intervalIntegral.integral_mono_on (by linarith) hcint.neg hDint
    intro a ha
    show -certDefect G (lift x a) ≤ fderiv ℝ G (lift x a) e
    have hg0 : 0 ≤ gradXNorm G (lift x a) := Real.sqrt_nonneg _
    have := le_max_right 0 (gradXNorm G (lift x a) - offsetDeriv G (lift x a))
    have hoff : offsetDeriv G (lift x a) = fderiv ℝ G (lift x a) e := rfl
    unfold certDefect
    linarith
  rw [intervalIntegral.integral_neg, hftc] at hmono
  linarith

end GeoRobustLearn.Dev.A
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.B

open GeoLipLearn.Agnostic GeoRobustLearn

theorem measurable_ouLin {n : ℕ} (s : ℝ) (h : Space n → ℝ) (hh : Measurable h) :
    Measurable (ouLin s h) := by
  unfold ouLin
  have : Measurable (fun p : Space n × Space n => ENNReal.ofReal (h (probe s p.1 p.2))) :=
    ENNReal.measurable_ofReal.comp (hh.comp (Dev.Gauss.measurable_probe s))
  exact this.lintegral_prod_right'

theorem exp_half_le_two {a : ℝ} (ha : |a| ≤ 1) : Real.exp (a ^ 2 / 2) ≤ 2 := by
  have h1 : a ^ 2 / 2 ≤ 1 / 2 := by
    have : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
    linarith
  have h2 : Real.exp (1 / 2) < 1 / (1 - 1 / 2) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  calc Real.exp (a ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h1
    _ ≤ 2 := by norm_num at h2; linarith

theorem lintegral_le_sqrt {n : ℕ} (h : Space n → ℝ) (hh : Measurable h) (h0 : ∀ y, 0 ≤ h y) :
    ∫⁻ w, ENNReal.ofReal (h w) ∂gaussian n ≤
      (∫⁻ w, ENNReal.ofReal (h w ^ 2) ∂gaussian n) ^ (1 / 2 : ℝ) := by
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (gaussian n) (p := 2) (q := 2)
    (by constructor <;> norm_num [Real.HolderConjugate])
    (ENNReal.measurable_ofReal.comp hh).aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, Function.comp_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hCS
  refine hCS.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (h0 _) (by norm_num)]
  simp

end GeoRobustLearn.Dev.B
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.B

open GeoLipLearn.Agnostic GeoRobustLearn

theorem part_i {d : ℕ} (hd : 1 ≤ d) (Q : GeoLipLearn.Agnostic.Poly (d+1)) (s : ℝ) (hs : 0 < s)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (max 0 (-(ou s (evalPoly Q) (lift x r) - ou s (evalPoly Q) (lift x (-r)))))
        ∂gaussian d ≤
      ENNReal.ofReal (4 * r / sigma s) *
        (∫⁻ w, ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2) ∂gaussian (d+1)) ^ (1 / 2 : ℝ) := by
  have hσ : 0 < sigma s := Dev.Harnack.sigma_pos hs
  set h := certDefect (evalPoly Q) with hh
  have hhm : Measurable h := Dev.P55.measurable_certDefect _
  have hh0 : ∀ y, 0 ≤ h y := fun y => le_max_left _ _
  set G := ou s (evalPoly Q) with hG
  set I := ∫⁻ w, ENNReal.ofReal (h w) ∂gaussian (d+1) with hI
  have hOu : Measurable (ouLin s h) := measurable_ouLin s h hhm
  -- pointwise bound in x
  have hptw : ∀ x : Space d, ENNReal.ofReal (max 0 (-(G (lift x r) - G (lift x (-r))))) ≤
      ∫⁻ a in Set.Ioc (-r) r, ouLin s h (lift x a) := by
    intro x
    obtain ⟨hint, hle⟩ := Dev.A.neg_W_le hd Q s hs x r hr0 hr1
    have hc0 : 0 ≤ ∫ a in (-r)..r, certDefect G (lift x a) :=
      intervalIntegral.integral_nonneg (by linarith) (fun a _ => le_max_left _ _)
    calc ENNReal.ofReal (max 0 (-(G (lift x r) - G (lift x (-r)))))
        ≤ ENNReal.ofReal (∫ a in (-r)..r, certDefect G (lift x a)) :=
          ENNReal.ofReal_le_ofReal (max_le hc0 hle)
      _ = ∫⁻ a in Set.Ioc (-r) r, ENNReal.ofReal (certDefect G (lift x a)) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hint)
            (Filter.Eventually.of_forall fun a => le_max_left _ _)
      _ ≤ ∫⁻ a in Set.Ioc (-r) r, ouLin s h (lift x a) :=
          lintegral_mono fun a => GeoRobustLearn.proposition_5_4 d hd Q s hs (lift x a)
  have hmeas2 : Measurable (fun p : Space d × ℝ => ouLin s h (lift p.1 p.2)) :=
    hOu.comp (Dev.Gauss.measurable_lift d)
  have hswap : ∫⁻ x, (∫⁻ a in Set.Ioc (-r) r, ouLin s h (lift x a)) ∂gaussian d =
      ∫⁻ a in Set.Ioc (-r) r, (∫⁻ x, ouLin s h (lift x a) ∂gaussian d) :=
    lintegral_lintegral_swap (μ := gaussian d) (ν := volume.restrict (Set.Ioc (-r) r))
      (f := fun x a => ouLin s h (lift x a)) hmeas2.aemeasurable
  have hper : ∀ a ∈ Set.Ioc (-r) r, ∫⁻ x, ouLin s h (lift x a) ∂gaussian d ≤
      ENNReal.ofReal (2 / sigma s) * I := by
    intro a ha
    have ha1 : |a| ≤ 1 := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have := Dev.Gauss.lintegral_ouE_le (d := d) hs a (fun w => ENNReal.ofReal (h w))
      (ENNReal.measurable_ofReal.comp hhm)
    refine this.trans ?_
    gcongr
    exact exp_half_le_two ha1
  calc ∫⁻ x, ENNReal.ofReal (max 0 (-(G (lift x r) - G (lift x (-r))))) ∂gaussian d
      ≤ ∫⁻ x, (∫⁻ a in Set.Ioc (-r) r, ouLin s h (lift x a)) ∂gaussian d := lintegral_mono hptw
    _ = ∫⁻ a in Set.Ioc (-r) r, (∫⁻ x, ouLin s h (lift x a) ∂gaussian d) := hswap
    _ ≤ ∫⁻ a in Set.Ioc (-r) r, ENNReal.ofReal (2 / sigma s) * I :=
        setLIntegral_mono' measurableSet_Ioc hper
    _ = ENNReal.ofReal (2 / sigma s) * I * ENNReal.ofReal (2 * r) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        congr 2; ring_nf
    _ = ENNReal.ofReal (4 * r / sigma s) * I := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp; ring
    _ ≤ _ := by
        gcongr
        exact lintegral_le_sqrt h hhm hh0

end GeoRobustLearn.Dev.B
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.B

open GeoLipLearn.Agnostic GeoRobustLearn

theorem ou_growth {n : ℕ} (Q : GeoLipLearn.Agnostic.Poly n) (s : ℝ) (hs : 0 < s) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ N : ℕ, ∀ z : Space n,
      |ou s (evalPoly Q) z| ≤ C' * (1 + ‖z‖) ^ N := by
  obtain ⟨C, hC, N, hb⟩ := Dev.Deriv.poly_bound Q
  have hρ1 : rho s ≤ 1 := by unfold rho; rw [Real.exp_le_one_iff]; linarith
  have hσ1 : sigma s ≤ 1 := by
    have h := Dev.Gauss.rho_sq_add_sigma_sq hs
    have := Dev.Deriv.rho_pos' s
    nlinarith
  have hσ0 := Dev.Deriv.sigma_nonneg s
  have hρ0 := (Dev.Deriv.rho_pos' s).le
  refine ⟨C * ∫ w, (1 + ‖w‖) ^ N ∂gaussian n, by
    have : 0 ≤ ∫ w, (1 + ‖w‖) ^ N ∂gaussian n := integral_nonneg fun w => by positivity
    positivity, N, fun z => ?_⟩
  have hint : Integrable (fun w : Space n => evalPoly Q (probe s z w)) (gaussian n) := by
    refine ((Dev.Deriv.integrable_moment n N).const_mul
      (C * (1 + rho s * (‖z‖ + 1) + sigma s) ^ N)).mono'
      ((Dev.Calc.diff_evalPoly Q).continuous.comp (by unfold probe; fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    exact le_trans (hb _).1 (Dev.A.dom_bound' s hs z C hC N z w (by linarith))
  unfold ou
  calc |∫ w, evalPoly Q (probe s z w) ∂gaussian n|
      ≤ ∫ w, |evalPoly Q (probe s z w)| ∂gaussian n := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := gaussian n)
          (fun w => evalPoly Q (probe s z w))
    _ ≤ ∫ w, C * (1 + ‖z‖) ^ N * (1 + ‖w‖) ^ N ∂gaussian n := by
        apply integral_mono hint.abs ((Dev.Deriv.integrable_moment n N).const_mul _)
        intro w
        refine le_trans (hb _).1 ?_
        have h1 := Dev.Deriv.norm_probe_le s hs z w
        have : 1 + ‖probe s z w‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by
          nlinarith [norm_nonneg w, norm_nonneg z, mul_le_mul hρ1 le_rfl (norm_nonneg z) zero_le_one,
            mul_le_mul hσ1 le_rfl (norm_nonneg w) zero_le_one]
        calc C * (1 + ‖probe s z w‖) ^ N ≤ C * ((1 + ‖z‖) * (1 + ‖w‖)) ^ N := by gcongr
          _ = _ := by rw [mul_pow]; ring
    _ = C * (1 + ‖z‖) ^ N * ∫ w, (1 + ‖w‖) ^ N ∂gaussian n := integral_const_mul _ _
    _ = _ := by ring

theorem integrable_slice {d : ℕ} (Q : GeoLipLearn.Agnostic.Poly (d+1)) (s : ℝ) (hs : 0 < s) (a : ℝ)
    (ha : |a| ≤ 1) :
    Integrable (fun x : Space d => ou s (evalPoly Q) (lift x a)) (gaussian d) := by
  obtain ⟨C', hC', N, hb⟩ := ou_growth Q s hs
  have hGd : Differentiable ℝ (ou s (evalPoly Q)) := fun z =>
    (Dev.Deriv.hasFDerivAt_ou Q s hs z).differentiableAt
  have hm : Measurable (fun x : Space d => ou s (evalPoly Q) (lift x a)) :=
    hGd.continuous.measurable.comp ((Dev.Gauss.measurable_lift d).comp (measurable_id.prodMk measurable_const))
  refine ((Dev.Deriv.integrable_moment d N).const_mul (C' * 2 ^ N)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine le_trans (hb _) ?_
  have h0 : ‖lift x 0‖ = ‖x‖ := by
    have := Dev.P55.norm_sq_lift x 0
    rw [zero_pow two_ne_zero, add_zero] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have h1 := Dev.A.norm_lift_le x a ha
  rw [h0] at h1
  have h2 : 1 + ‖lift x a‖ ≤ 2 * (1 + ‖x‖) := by linarith [norm_nonneg x]
  calc C' * (1 + ‖lift x a‖) ^ N ≤ C' * (2 * (1 + ‖x‖)) ^ N := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem integrable_W {d : ℕ} (Q : GeoLipLearn.Agnostic.Poly (d+1)) (s : ℝ) (hs : 0 < s) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Integrable (fun x : Space d => ou s (evalPoly Q) (lift x r) - ou s (evalPoly Q) (lift x (-r)))
      (gaussian d) :=
  (integrable_slice Q s hs r (by rw [abs_of_nonneg hr0]; exact hr1)).sub
    (integrable_slice Q s hs (-r) (by rw [abs_neg, abs_of_nonneg hr0]; exact hr1))

end GeoRobustLearn.Dev.B

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem chk_proposition_5_7 (d : ℕ) (hd : 1 ≤ d) (Q : GeoLipLearn.Agnostic.Poly (d+1))
    (s : ℝ) (hs : 0 < s)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let W : Space d → ℝ := fun x => ou s (evalPoly Q) (lift x r) - ou s (evalPoly Q) (lift x (-r))
    let Dsq : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2) ∂gaussian (d+1)
    (∫⁻ x, ENNReal.ofReal (max 0 (-W x)) ∂gaussian d ≤
      ENNReal.ofReal (4 * r / sigma s) * Dsq ^ (1 / 2 : ℝ)) ∧
    (∀ K : ℝ, 0 ≤ K → ∫ x, W x ∂gaussian d ≤ K * r →
      ∫⁻ x, ENNReal.ofReal (max 0 (W x)) ∂gaussian d ≤
        ENNReal.ofReal (K * r) + ENNReal.ofReal (4 * r / sigma s) * Dsq ^ (1 / 2 : ℝ)) := by
  intro W Dsq
  have hi := Dev.B.part_i hd Q s hs r hr0 hr1
  refine ⟨hi, fun K hK hW => ?_⟩
  have hWi : Integrable W (gaussian d) := Dev.B.integrable_W Q s hs r hr0 hr1
  have hmi : Integrable (fun x => max 0 (-W x)) (gaussian d) := by
    have := hWi.neg.pos_part
    simpa [max_comm] using this
  have hMi : Integrable (fun x => max 0 (W x)) (gaussian d) := by
    have := hWi.pos_part
    simpa [max_comm] using this
  have hsplit : ∀ x, max 0 (W x) = W x + max 0 (-W x) := by
    intro x
    rcases le_total 0 (W x) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h1 : ∫⁻ x, ENNReal.ofReal (max 0 (W x)) ∂gaussian d =
      ENNReal.ofReal (∫ x, max 0 (W x) ∂gaussian d) :=
    (ofReal_integral_eq_lintegral_ofReal hMi (Filter.Eventually.of_forall fun x => le_max_left _ _)).symm
  have h2 : ∫⁻ x, ENNReal.ofReal (max 0 (-W x)) ∂gaussian d =
      ENNReal.ofReal (∫ x, max 0 (-W x) ∂gaussian d) :=
    (ofReal_integral_eq_lintegral_ofReal hmi (Filter.Eventually.of_forall fun x => le_max_left _ _)).symm
  have h3 : ∫ x, max 0 (W x) ∂gaussian d = ∫ x, W x ∂gaussian d + ∫ x, max 0 (-W x) ∂gaussian d := by
    simp_rw [hsplit]
    exact integral_add hWi hmi
  have hm0 : 0 ≤ ∫ x, max 0 (-W x) ∂gaussian d := integral_nonneg fun x => le_max_left _ _
  calc ∫⁻ x, ENNReal.ofReal (max 0 (W x)) ∂gaussian d
      = ENNReal.ofReal (∫ x, W x ∂gaussian d + ∫ x, max 0 (-W x) ∂gaussian d) := by rw [h1, h3]
    _ ≤ ENNReal.ofReal (K * r + ∫ x, max 0 (-W x) ∂gaussian d) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (K * r) + ENNReal.ofReal (∫ x, max 0 (-W x) ∂gaussian d) :=
        ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (K * r) + ∫⁻ x, ENNReal.ofReal (max 0 (-W x)) ∂gaussian d := by rw [h2]
    _ ≤ _ := by gcongr

end GeoRobustLearn
end

theorem solution : type_of% @GeoRobustLearn.chk_proposition_5_7 := @GeoRobustLearn.chk_proposition_5_7
