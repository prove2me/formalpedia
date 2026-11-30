-- Prove2me | solution 1 for AMPLowDeg.RankOne.bessel_eta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.878498+00:00
-- url     : https://prove2.me/submissions/3b3c6639-26d1-4b4b-b950-a6cabe171386

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
import Theorems.hex_a9.hex_5c.Thm_HighDimProb_RandomProcesses_gaussian_integration_by_parts

open MeasureTheory ProbabilityTheory

namespace AMPLD_FD

/-- `C t^a ≤ t²/4 + K` for `t ≥ 0`, `a < 2`. -/
lemma rpow_le_sq_add (C a : ℝ) (ha : a < 2) (ha0 : 0 < a) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → C * t ^ a ≤ t ^ 2 / 4 + K := by
  set C' := max C 0 with hC'
  set R : ℝ := max 1 ((4 * C') ^ (1 / (2 - a))) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  refine ⟨C' * R ^ a, fun t ht => ?_⟩
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have h1 : C * t ^ a ≤ C' * t ^ a :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht _)
  refine h1.trans ?_
  rcases le_or_gt t R with htR | htR
  · have : C' * t ^ a ≤ C' * R ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htR ha0.le) hC'0
    nlinarith [sq_nonneg t]
  · have htpos : 0 < t := lt_trans hRpos htR
    have hsplit : t ^ a = t ^ (a - 2) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add htpos]; norm_num
    have hle : t ^ (a - 2) ≤ R ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos hRpos htR.le (by linarith)
    have hR2 : 4 * C' ≤ R ^ (2 - a) := by
      have h4 : 0 ≤ 4 * C' := by positivity
      have : (4 * C') ^ (1 / (2 - a)) ≤ R := le_max_right _ _
      calc 4 * C' = ((4 * C') ^ (1 / (2 - a))) ^ (2 - a) := by
              rw [← Real.rpow_mul h4, one_div_mul_cancel (by linarith : (2 - a) ≠ 0), Real.rpow_one]
        _ ≤ R ^ (2 - a) := Real.rpow_le_rpow (Real.rpow_nonneg h4 _) this (by linarith)
    have hRa : R ^ (a - 2) * R ^ (2 - a) = 1 := by
      rw [← Real.rpow_add hRpos]; simp
    have hkey : C' * R ^ (a - 2) ≤ 1 / 4 := by
      have hpos : 0 < R ^ (a - 2) := Real.rpow_pos_of_pos hRpos _
      nlinarith
    have : C' * t ^ a ≤ t ^ 2 / 4 := by
      rw [hsplit]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      calc C' * (t ^ (a - 2) * t ^ 2) ≤ C' * (R ^ (a - 2) * t ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle ht2) hC'0
        _ = (C' * R ^ (a - 2)) * t ^ 2 := by ring
        _ ≤ (1 / 4) * t ^ 2 := mul_le_mul_of_nonneg_right hkey ht2
        _ = t ^ 2 / 4 := by ring
    have : 0 ≤ C' * R ^ a := mul_nonneg hC'0 (Real.rpow_nonneg hRpos.le _)
    linarith

lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by
  have h1 : (1 + t) ^ n ≤ (2 * max 1 t) ^ n := by
    apply pow_le_pow_left₀ (by linarith)
    have := le_max_left 1 t; have := le_max_right 1 t; linarith
  have h2 : (max 1 t) ^ n ≤ 1 + t ^ n := by
    rcases le_total 1 t with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ht n]
    · rw [max_eq_left h]; simp [pow_nonneg ht n]
  calc (1 + t) ^ n ≤ (2 * max 1 t) ^ n := h1
    _ = 2 ^ n * (max 1 t) ^ n := by rw [mul_pow]
    _ ≤ 2 ^ n * (1 + t ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Integrability of `|y|^n exp(C|y|^a)` against the standard Gaussian. -/
lemma integrable_pow_exp (n : ℕ) (C a : ℝ) (ha : a < 2) (ha0 : 0 < a) :
    Integrable (fun y : ℝ => |y| ^ n * Real.exp (C * |y| ^ a)) (gaussianReal 0 1) := by
  obtain ⟨K, hK⟩ := rpow_le_sq_add C a ha ha0
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hb : Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-(1/4 : ℝ) * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by have := n.cast_nonneg (α := ℝ); linarith)
  have hb' : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp K *
      (|x| ^ n * Real.exp (-(1/4 : ℝ) * x ^ 2))) := by
    refine Integrable.const_mul ?_ _
    refine hb.norm.congr (ae_of_all _ fun x => ?_)
    simp only [Real.rpow_natCast, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _)]
  refine hb'.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact Measurable.aestronglyMeasurable
      ((measurable_gaussianPDF 0 1).ennreal_toReal.smul (by fun_prop))
  · rw [toReal_gaussianPDF, smul_eq_mul, Real.norm_eq_abs]
    have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      simp [gaussianPDFReal]
    rw [hpdf, abs_of_nonneg (by positivity)]
    have hK' := hK |x| (abs_nonneg x)
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (C * |x| ^ a) ≤
        Real.exp K * Real.exp (-(1/4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hx2] at hK'; linarith
    have hs : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hp : 0 ≤ |x| ^ n := by positivity
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (|x| ^ n * Real.exp (C * |x| ^ a))
        = (Real.sqrt (2 * Real.pi))⁻¹ * |x| ^ n *
            (Real.exp (-x ^ 2 / 2) * Real.exp (C * |x| ^ a)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * |x| ^ n *
            (Real.exp K * Real.exp (-(1/4 : ℝ) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hs hp)
      _ = _ := by ring

lemma integrable_onepow_exp (n : ℕ) (C a : ℝ) (ha : a < 2) (ha0 : 0 < a) :
    Integrable (fun y : ℝ => (1 + |y|) ^ n * Real.exp (C * |y| ^ a)) (gaussianReal 0 1) := by
  have h0 := integrable_pow_exp 0 C a ha ha0
  have hn := integrable_pow_exp n C a ha ha0
  refine ((h0.add hn).const_mul (2 ^ n)).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := one_add_pow_le |y| (abs_nonneg y) n
    have he := Real.exp_pos (C * |y| ^ a)
    simp only [Pi.add_apply, pow_zero, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right this he.le]

lemma poly_bound (p : Polynomial ℝ) : ∃ K : ℝ, ∀ y : ℝ,
    |p.eval y| ≤ K * (1 + |y|) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|, fun y => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc |y| ^ i ≤ (1 + |y|) ^ i := pow_le_pow_left₀ (abs_nonneg y) (by linarith) i
    _ ≤ (1 + |y|) ^ p.natDegree := pow_le_pow_right₀ (by linarith [abs_nonneg y]) hi'

lemma integrable_poly_mul' (p : Polynomial ℝ) (g : ℝ → ℝ) (hg : Continuous g) (A B a : ℝ)
    (ha : a < 2) (ha0 : 0 < a) (hgb : ∀ y, |g y| ≤ A * Real.exp (B * |y| ^ a)) :
    Integrable (fun y => p.eval y * g y) (gaussianReal 0 1) := by
  obtain ⟨K, hK⟩ := poly_bound p
  refine ((integrable_onepow_exp p.natDegree B a ha ha0).const_mul (K * A)).mono' ?_
    (ae_of_all _ fun y => ?_)
  · exact (p.continuous.mul hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := hK y
    have h2 := hgb y
    have h3 : 0 ≤ |g y| := abs_nonneg _
    have h4 : 0 ≤ |p.eval y| := abs_nonneg _
    calc |p.eval y| * |g y| ≤ (K * (1 + |y|) ^ p.natDegree) * (A * Real.exp (B * |y| ^ a)) :=
          mul_le_mul h1 h2 h3 (h4.trans h1)
      _ = K * A * ((1 + |y|) ^ p.natDegree * Real.exp (B * |y| ^ a)) := by ring

lemma integrable_poly_mul (p : Polynomial ℝ) (g : ℝ → ℝ) (hg : Continuous g) (C a : ℝ)
    (ha : a < 2) (ha0 : 0 < a) (hgb : ∀ y, |g y| ≤ C * Real.exp (C * |y| ^ a)) :
    Integrable (fun y => p.eval y * g y) (gaussianReal 0 1) :=
  integrable_poly_mul' p g hg C C a ha ha0 hgb

/-- The (unnormalized) probabilists' Hermite polynomial over ℝ. -/
noncomputable def He (k : ℕ) : Polynomial ℝ := (Polynomial.hermite k).map (Int.castRingHom ℝ)

lemma He_succ (k : ℕ) : He (k + 1) = Polynomial.X * He k - Polynomial.derivative (He k) := by
  simp [He, Polynomial.hermite_succ, Polynomial.derivative_map]

lemma He_zero : He 0 = 1 := by simp [He]

/-- Core identity `E[He_k(y) f(y)] = E[f^{(k)}(y)]`. -/
lemma core (C a : ℝ) (ha : a < 2) (ha0 : 0 < a) (k : ℕ) : ∀ f : ℝ → ℝ, ContDiff ℝ k f →
    (∀ j ≤ k, ∀ y : ℝ, |iteratedDeriv j f y| ≤ C * Real.exp (C * |y| ^ a)) →
    ∫ y, (He k).eval y * f y ∂(gaussianReal 0 1) =
      ∫ y, iteratedDeriv k f y ∂(gaussianReal 0 1) := by
  induction k with
  | zero => intro f _ _; simp [He_zero]
  | succ k ih =>
    intro f hf hb
    have hdf : Differentiable ℝ f := hf.differentiable (by simp)
    have hf2 : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
    have hf' : ContDiff ℝ k (deriv f) := (contDiff_succ_iff_deriv.mp hf2).2.2
    have hfc : Continuous f := hf.continuous
    have hdfc : Continuous (deriv f) := hf'.continuous
    have hb0 : ∀ y, |f y| ≤ C * Real.exp (C * |y| ^ a) := by
      intro y; simpa using hb 0 (by omega) y
    have hb1 : ∀ y, |deriv f y| ≤ C * Real.exp (C * |y| ^ a) := by
      intro y; simpa using hb 1 (by omega) y
    have hbk : ∀ j ≤ k, ∀ y, |iteratedDeriv j (deriv f) y| ≤ C * Real.exp (C * |y| ^ a) := by
      intro j hj y
      rw [← iteratedDeriv_succ']
      exact hb (j + 1) (by omega) y
    have IH := ih (deriv f) hf' hbk
    rw [iteratedDeriv_succ', ← IH]
    -- Stein with F = He_k * f
    have hS := HighDimProb.RandomProcesses.gaussian_integration_by_parts
      (f := fun y => (He k).eval y * f y)
      (f' := fun y => (Polynomial.derivative (He k)).eval y * f y + (He k).eval y * deriv f y)
      (fun x => ((He k).hasDerivAt x).mul (hdf x).hasDerivAt)
      (integrable_poly_mul (He k) f hfc C a ha ha0 hb0)
      ((integrable_poly_mul _ f hfc C a ha ha0 hb0).add
        (integrable_poly_mul (He k) _ hdfc C a ha ha0 hb1))
      (by
        have := integrable_poly_mul (Polynomial.X * He k) f hfc C a ha ha0 hb0
        refine this.congr (ae_of_all _ fun y => ?_)
        simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring)
    have i1 := integrable_poly_mul (Polynomial.X * He k) f hfc C a ha ha0 hb0
    have i2 := integrable_poly_mul (Polynomial.derivative (He k)) f hfc C a ha ha0 hb0
    have i3 := integrable_poly_mul (He k) (deriv f) hdfc C a ha ha0 hb1
    have e1 : ∫ y, (He (k + 1)).eval y * f y ∂(gaussianReal 0 1) =
        ∫ y, (Polynomial.X * He k).eval y * f y ∂(gaussianReal 0 1) -
          ∫ y, (Polynomial.derivative (He k)).eval y * f y ∂(gaussianReal 0 1) := by
      rw [← integral_sub i1 i2]
      congr 1; funext y; rw [He_succ]; simp only [Polynomial.eval_sub]; ring
    have e2 : ∫ y, (Polynomial.X * He k).eval y * f y ∂(gaussianReal 0 1) =
        ∫ y, y * ((He k).eval y * f y) ∂(gaussianReal 0 1) := by
      congr 1; funext y; simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring
    rw [e1, e2, ← hS, integral_add i2 i3]
    ring


lemma iteratedDeriv_poly (n : ℕ) : ∀ p : Polynomial ℝ,
    iteratedDeriv n (fun x => p.eval x) = fun x => (Polynomial.derivative^[n] p).eval x := by
  induction n with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    rw [iteratedDeriv_succ']
    have : deriv (fun x => p.eval x) = fun x => (Polynomial.derivative p).eval x :=
      funext fun x => Polynomial.deriv p
    rw [this, ih, Function.iterate_succ_apply]

/-- every polynomial is bounded by `C exp(C|y|)`. -/
lemma poly_exp_bound (p : Polynomial ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
    |p.eval y| ≤ C * Real.exp (C * |y| ^ (1 : ℝ)) := by
  obtain ⟨K, hK⟩ := poly_bound p
  set d := p.natDegree
  refine ⟨max 1 (max K 0 * d.factorial * Real.exp 1), by positivity, fun y => ?_⟩
  rw [Real.rpow_one]
  have hy := abs_nonneg y
  have h1 : (1 + |y|) ^ d ≤ d.factorial * Real.exp (1 + |y|) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + |y|) (by linarith) d
    have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    rw [div_le_iff₀ hf] at this; linarith
  have hK0 : K ≤ max K 0 := le_max_left _ _
  have hK0' : 0 ≤ max K 0 := le_max_right _ _
  have h2 : |p.eval y| ≤ max K 0 * d.factorial * Real.exp 1 * Real.exp |y| := by
    have := hK y
    have hp : 0 ≤ (1 + |y|) ^ d := by positivity
    calc |p.eval y| ≤ K * (1 + |y|) ^ d := this
      _ ≤ max K 0 * (1 + |y|) ^ d := mul_le_mul_of_nonneg_right hK0 hp
      _ ≤ max K 0 * (d.factorial * Real.exp (1 + |y|)) := mul_le_mul_of_nonneg_left h1 hK0'
      _ = _ := by rw [Real.exp_add]; ring
  set M := max 1 (max K 0 * d.factorial * Real.exp 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : max K 0 * d.factorial * Real.exp 1 ≤ M := le_max_right _ _
  have he : Real.exp |y| ≤ Real.exp (M * |y|) := Real.exp_le_exp.mpr (by nlinarith)
  calc |p.eval y| ≤ max K 0 * d.factorial * Real.exp 1 * Real.exp |y| := h2
    _ ≤ M * Real.exp (M * |y|) :=
      mul_le_mul hM2 he (Real.exp_pos _).le (by linarith)

lemma bound_mono {C C' : ℝ} (h0 : 0 ≤ C) (h : C ≤ C') (t : ℝ) (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le
    (h0.trans h)

lemma poly_iter_bound (p : Polynomial ℝ) (k : ℕ) : ∃ C : ℝ, ∀ j ≤ k, ∀ y : ℝ,
    |iteratedDeriv j (fun x => p.eval x) y| ≤ C * Real.exp (C * |y| ^ (1 : ℝ)) := by
  induction k with
  | zero =>
    obtain ⟨C, _, hC⟩ := poly_exp_bound p
    refine ⟨C, fun j hj y => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using hC y
  | succ k ih =>
    obtain ⟨C1, hC1⟩ := ih
    obtain ⟨C2, hC20, hC2⟩ := poly_exp_bound (Polynomial.derivative^[k + 1] p)
    refine ⟨max C1 C2, fun j hj y => ?_⟩
    have hyp : 0 ≤ |y| ^ (1 : ℝ) := by positivity
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · have := hC1 j (by omega) y
      have hC10 : 0 ≤ C1 := by
        by_contra hneg
        push Not at hneg
        have : C1 * Real.exp (C1 * |y| ^ (1 : ℝ)) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
        linarith [abs_nonneg (iteratedDeriv j (fun x => p.eval x) y)]
      exact this.trans (bound_mono hC10 (le_max_left _ _) _ hyp)
    · obtain rfl : j = k + 1 := by omega
      rw [iteratedDeriv_poly]
      exact (hC2 y).trans (bound_mono hC20 (le_max_right _ _) _ hyp)

lemma He_monic (k : ℕ) : (He k).Monic := (Polynomial.hermite_monic k).map _

lemma He_natDegree (k : ℕ) : (He k).natDegree = k := by
  rw [He, (Polynomial.hermite_monic k).natDegree_map, Polynomial.natDegree_hermite]

lemma iter_He_self (k : ℕ) : Polynomial.derivative^[k] (He k) = Polynomial.C (k.factorial : ℝ) := by
  have hdeg : (Polynomial.derivative^[k] (He k)).natDegree ≤ 0 := by
    have := Polynomial.natDegree_iterate_derivative (He k) k
    rw [He_natDegree] at this; simpa using this
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, Polynomial.coeff_iterate_derivative]
  congr 1
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  have : (He k).coeff k = 1 := by
    have := (He_monic k).leadingCoeff
    rwa [Polynomial.leadingCoeff, He_natDegree] at this
  rw [this, mul_one]

lemma iter_He_lt {j k : ℕ} (h : j < k) : Polynomial.derivative^[k] (He j) = 0 :=
  Polynomial.iterate_derivative_eq_zero (by rw [He_natDegree]; exact h)

/-- `E[He_j He_k] = k! 1{j=k}` for `j ≤ k`. -/
lemma He_inner_le {j k : ℕ} (hjk : j ≤ k) :
    ∫ y, (He k).eval y * (He j).eval y ∂(gaussianReal 0 1) = if j = k then (k.factorial : ℝ) else 0 := by
  obtain ⟨C, hC⟩ := poly_iter_bound (He j) k
  have hcd : ContDiff ℝ k (fun x => (He j).eval x) := by
    have := Polynomial.contDiff_aeval (𝕜 := ℝ) (He j) (k : WithTop ℕ∞)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
  rw [core C 1 (by norm_num) one_pos k _ hcd hC, iteratedDeriv_poly]
  split_ifs with h
  · subst h; rw [iter_He_self]; simp
  · rw [iter_He_lt (lt_of_le_of_ne hjk h)]; simp


lemma polygrowth_exp (g : ℝ → ℝ) (A : ℝ) (L : ℕ) (h : ∀ y, |g y| ≤ A * (1 + |y|) ^ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |g y| ≤ C * Real.exp (C * |y| ^ (1 : ℝ)) := by
  refine ⟨max 1 (max A 0 * L.factorial * Real.exp 1), by positivity, fun y => ?_⟩
  rw [Real.rpow_one]
  have hy := abs_nonneg y
  have h1 : (1 + |y|) ^ L ≤ L.factorial * Real.exp (1 + |y|) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + |y|) (by linarith) L
    have hf : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
    rw [div_le_iff₀ hf] at this; linarith
  have hK0 : A ≤ max A 0 := le_max_left _ _
  have hK0' : 0 ≤ max A 0 := le_max_right _ _
  have h2 : |g y| ≤ max A 0 * L.factorial * Real.exp 1 * Real.exp |y| := by
    have hp : 0 ≤ (1 + |y|) ^ L := by positivity
    calc |g y| ≤ A * (1 + |y|) ^ L := h y
      _ ≤ max A 0 * (1 + |y|) ^ L := mul_le_mul_of_nonneg_right hK0 hp
      _ ≤ max A 0 * (L.factorial * Real.exp (1 + |y|)) := mul_le_mul_of_nonneg_left h1 hK0'
      _ = _ := by rw [Real.exp_add]; ring
  set M := max 1 (max A 0 * L.factorial * Real.exp 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : max A 0 * L.factorial * Real.exp 1 ≤ M := le_max_right _ _
  have he : Real.exp |y| ≤ Real.exp (M * |y|) := Real.exp_le_exp.mpr (by nlinarith)
  calc |g y| ≤ max A 0 * L.factorial * Real.exp 1 * Real.exp |y| := h2
    _ ≤ M * Real.exp (M * |y|) :=
      mul_le_mul hM2 he (Real.exp_pos _).le (by linarith)

lemma combine (F : ℕ → ℝ → ℝ) (k : ℕ)
    (h : ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |F j y| ≤ C * Real.exp (C * |y| ^ (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ y, |F j y| ≤ C * Real.exp (C * |y| ^ (1 : ℝ)) := by
  induction k with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := h 0 le_rfl
    refine ⟨C, hC0, fun j hj y => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hC y
  | succ k ih =>
    obtain ⟨C1, hC10, hC1⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨C2, hC20, hC2⟩ := h (k + 1) le_rfl
    refine ⟨max C1 C2, le_max_of_le_left hC10, fun j hj y => ?_⟩
    have hyp : 0 ≤ |y| ^ (1 : ℝ) := by positivity
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact (hC1 j (by omega) y).trans (bound_mono hC10 (le_max_left _ _) _ hyp)
    · obtain rfl : j = k + 1 := by omega
      exact (hC2 y).trans (bound_mono hC20 (le_max_right _ _) _ hyp)

lemma affine_le (b c z : ℝ) : 1 + |b + c * z| ≤ (1 + |b|) * (1 + |c|) * (1 + |z|) := by
  have h1 : |b + c * z| ≤ |b| + |c| * |z| := by
    calc |b + c * z| ≤ |b| + |c * z| := abs_add_le _ _
      _ = |b| + |c| * |z| := by rw [abs_mul]
  have hb := abs_nonneg b; have hc := abs_nonneg c; have hz := abs_nonneg z
  nlinarith [mul_nonneg hb hc, mul_nonneg hb hz, mul_nonneg hc hz,
    mul_nonneg (mul_nonneg hb hc) hz]

lemma iter_affine (η : ℝ → ℝ) (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (b c : ℝ) (j : ℕ) :
    iteratedDeriv j (fun z => η (b + c * z)) = fun z => c ^ j * iteratedDeriv j η (b + c * z) := by
  have hg : ContDiff ℝ j (fun w => η (b + w)) :=
    (hη.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  have e1 := iteratedDeriv_comp_const_mul hg c
  have e2 := iteratedDeriv_comp_const_add j η b
  rw [e1, e2]

/-- the `exp`-growth bound for all derivatives of `z ↦ η(b + c z)` up to order `k`. -/
lemma affine_bound (η : ℝ → ℝ) (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∃ L : ℕ, ∀ x : ℝ, |iteratedDeriv j η x| ≤ C * (1 + |x|) ^ L)
    (b c : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ y : ℝ,
      |iteratedDeriv j (fun z => η (b + c * z)) y| ≤ C * Real.exp (C * |y| ^ (1 : ℝ)) := by
  apply combine (fun j y => iteratedDeriv j (fun z => η (b + c * z)) y) k
  intro j _
  obtain ⟨C, L, hC⟩ := hb j
  have hC0 : 0 ≤ C := by
    have := hC 0; simp at this; linarith [abs_nonneg (iteratedDeriv j η 0)]
  apply polygrowth_exp _ (|c| ^ j * C * ((1 + |b|) * (1 + |c|)) ^ L) L
  intro y
  rw [iter_affine η hη b c j, abs_mul, abs_pow]
  have h1 := hC (b + c * y)
  have h2 : (1 + |b + c * y|) ^ L ≤ ((1 + |b|) * (1 + |c|) * (1 + |y|)) ^ L :=
    pow_le_pow_left₀ (by positivity) (affine_le b c y) L
  have hcj : 0 ≤ |c| ^ j := by positivity
  calc |c| ^ j * |iteratedDeriv j η (b + c * y)| ≤ |c| ^ j * (C * (1 + |b + c * y|) ^ L) :=
        mul_le_mul_of_nonneg_left h1 hcj
    _ ≤ |c| ^ j * (C * ((1 + |b|) * (1 + |c|) * (1 + |y|)) ^ L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC0) hcj
    _ = _ := by rw [mul_pow]; ring

/-- normalized Hermite polynomial as a polynomial. -/
noncomputable def Hn (k : ℕ) : Polynomial ℝ := Polynomial.C (1 / Real.sqrt (k.factorial)) * He k

lemma Hn_eval (k : ℕ) (y : ℝ) : (Hn k).eval y = (1 / Real.sqrt (k.factorial)) * (He k).eval y := by
  simp [Hn]

lemma Hn_orth (j k : ℕ) :
    ∫ y, (Hn j).eval y * (Hn k).eval y ∂(gaussianReal 0 1) = if j = k then 1 else 0 := by
  have key : ∀ j k : ℕ, j ≤ k →
      ∫ y, (Hn j).eval y * (Hn k).eval y ∂(gaussianReal 0 1) = if j = k then 1 else 0 := by
    intro j k hjk
    have e : (fun y => (Hn j).eval y * (Hn k).eval y) = fun y =>
        (1 / (Real.sqrt (j.factorial) * Real.sqrt (k.factorial))) *
          ((He k).eval y * (He j).eval y) := by
      funext y; rw [Hn_eval, Hn_eval]; field_simp
    rw [e, integral_const_mul, He_inner_le hjk]
    split_ifs with h
    · subst h
      have hpos : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      rw [Real.mul_self_sqrt hpos.le]; field_simp
    · simp
  rcases le_total j k with h | h
  · exact key j k h
  · have := key k j h
    rw [show (fun y => (Hn j).eval y * (Hn k).eval y) = fun y => (Hn k).eval y * (Hn j).eval y from
      funext fun y => mul_comm _ _, this]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]

/-- Bessel's inequality for the Hermite system. -/
lemma bessel_fin (φ : ℝ → ℝ) (hφc : Continuous φ) (Cφ : ℝ)
    (hφ : ∀ y, |φ y| ≤ Cφ * Real.exp (Cφ * |y| ^ (1 : ℝ))) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (∫ y, (Hn k).eval y * φ y ∂(gaussianReal 0 1)) ^ 2 ≤
      ∫ y, φ y ^ 2 ∂(gaussianReal 0 1) := by
  set R := Finset.range (m + 1)
  set c : ℕ → ℝ := fun k => ∫ y, (Hn k).eval y * φ y ∂(gaussianReal 0 1) with hc
  have iφ2 : Integrable (fun y => φ y ^ 2) (gaussianReal 0 1) := by
    have := integrable_poly_mul' 1 (fun y => φ y ^ 2) (by fun_prop) (Cφ ^ 2) (2 * Cφ) 1
      (by norm_num) one_pos (fun y => by
        have h := hφ y
        have h0 : 0 ≤ |φ y| := abs_nonneg _
        rw [abs_pow]
        calc |φ y| ^ 2 ≤ (Cφ * Real.exp (Cφ * |y| ^ (1 : ℝ))) ^ 2 := pow_le_pow_left₀ h0 h 2
          _ = Cφ ^ 2 * Real.exp (2 * Cφ * |y| ^ (1 : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
    simpa using this
  have iφk : ∀ k, Integrable (fun y => (Hn k).eval y * φ y) (gaussianReal 0 1) := fun k =>
    integrable_poly_mul (Hn k) φ hφc Cφ 1 (by norm_num) one_pos hφ
  have ijk : ∀ j k, Integrable (fun y => (Hn j).eval y * (Hn k).eval y) (gaussianReal 0 1) := by
    intro j k
    have := integrable_poly_mul' (Hn j * Hn k) (fun _ => (1 : ℝ)) continuous_const 1 0 1
      (by norm_num) one_pos (fun y => by simp)
    simpa [Polynomial.eval_mul] using this
  have hexp : ∀ y, (φ y - ∑ k ∈ R, c k * (Hn k).eval y) ^ 2 =
      (φ y ^ 2 - 2 * ∑ k ∈ R, c k * ((Hn k).eval y * φ y)) +
        ∑ j ∈ R, ∑ k ∈ R, c j * c k * ((Hn j).eval y * (Hn k).eval y) := by
    intro y
    have h1 : (∑ k ∈ R, c k * (Hn k).eval y) ^ 2 =
        ∑ j ∈ R, ∑ k ∈ R, c j * c k * ((Hn j).eval y * (Hn k).eval y) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have h2 : φ y * ∑ k ∈ R, c k * (Hn k).eval y = ∑ k ∈ R, c k * ((Hn k).eval y * φ y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← h1, ← h2]; ring
  have I1 : Integrable (fun y => 2 * ∑ k ∈ R, c k * ((Hn k).eval y * φ y)) (gaussianReal 0 1) :=
    (integrable_finsetSum R fun k _ => (iφk k).const_mul (c k)).const_mul 2
  have I2 : Integrable (fun y => ∑ j ∈ R, ∑ k ∈ R, c j * c k * ((Hn j).eval y * (Hn k).eval y))
      (gaussianReal 0 1) :=
    integrable_finsetSum R fun j _ => integrable_finsetSum R fun k _ => (ijk j k).const_mul _
  have hnn : 0 ≤ ∫ y, (φ y - ∑ k ∈ R, c k * (Hn k).eval y) ^ 2 ∂(gaussianReal 0 1) :=
    integral_nonneg fun y => sq_nonneg _
  have I0 : Integrable (fun y => φ y ^ 2 - 2 * ∑ k ∈ R, c k * ((Hn k).eval y * φ y))
      (gaussianReal 0 1) := iφ2.sub I1
  rw [integral_congr_ae (ae_of_all _ hexp), integral_add I0 I2, integral_sub iφ2 I1,
    integral_const_mul, integral_finsetSum R (fun k _ => (iφk k).const_mul (c k)),
    integral_finsetSum R (fun j _ => integrable_finsetSum R fun k _ => (ijk j k).const_mul _)]
    at hnn
  simp only [integral_const_mul] at hnn
  have e3 : ∀ j ∈ R, ∫ y, ∑ k ∈ R, c j * c k * ((Hn j).eval y * (Hn k).eval y) ∂(gaussianReal 0 1)
      = c j * c j := by
    intro j hj
    rw [integral_finsetSum R (fun k _ => (ijk j k).const_mul _)]
    simp only [integral_const_mul, Hn_orth, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq R j]; simp [hj]
  rw [Finset.sum_congr rfl e3] at hnn
  have e4 : ∑ k ∈ R, c k * c k = ∑ k ∈ R, c k ^ 2 := Finset.sum_congr rfl fun k _ => by ring
  rw [e4] at hnn
  show ∑ k ∈ R, c k ^ 2 ≤ _
  linarith

lemma sq_bound_eq (C X A B : ℝ) (L : ℕ) :
    (C * (X * (A * B)) ^ L) ^ 2 = C ^ 2 * X ^ (2 * L) * (A ^ (2 * L) * B ^ (2 * L)) := by
  rw [mul_pow, ← pow_mul, mul_pow, mul_pow, mul_comm L 2]; ring

end AMPLD_FD

open AMPLowDeg.RankOne AMPLD_FD
open Classical

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), s ^ k * aCoef π s k / (k.factorial : ℝ) ≤
      ∫ p, (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1)) := by
  obtain ⟨-, -, -, hps, heta, -⟩ := post_regular π s hs
  have hP : PolySmooth (eta π s) := heta ▸ hps 1
  obtain ⟨hηc, hηb⟩ := hP
  set η := eta π s with hη_def
  have hηcont : Continuous η := hηc.continuous
  set R := Finset.range (m + 1)
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  -- pointwise Bessel inequality in `t`
  have key_t : ∀ t : ℝ, ∑ k ∈ R, s ^ k * (gAvg s t (iteratedDeriv k η)) ^ 2 / (k.factorial : ℝ) ≤
      ∫ z, (η (s * t + Real.sqrt s * z)) ^ 2 ∂(gaussianReal 0 1) := by
    intro t
    obtain ⟨C0, _, hC0⟩ := affine_bound η hηc hηb (s * t) (Real.sqrt s) 0
    have hb := bessel_fin (fun z => η (s * t + Real.sqrt s * z)) (by fun_prop) C0
      (fun y => by simpa using hC0 0 le_rfl y) m
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) hb
    obtain ⟨Ck, _, hCk⟩ := affine_bound η hηc hηb (s * t) (Real.sqrt s) k
    have hcd : ContDiff ℝ k (fun z => η (s * t + Real.sqrt s * z)) :=
      (hηc.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have hcore := core Ck 1 (by norm_num) one_pos k _ hcd hCk
    rw [iter_affine η hηc, integral_const_mul] at hcore
    have e : ∫ y, (Hn k).eval y * η (s * t + Real.sqrt s * y) ∂(gaussianReal 0 1) =
        (1 / Real.sqrt (k.factorial)) * (Real.sqrt s ^ k * gAvg s t (iteratedDeriv k η)) := by
      rw [gAvg, ← hcore, ← integral_const_mul]
      congr 1; funext y; rw [Hn_eval]; ring
    rw [e, mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hss, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
    ring
  -- product integrability
  obtain ⟨C0, L0, hC0⟩ := hηb 0
  simp only [iteratedDeriv_zero] at hC0
  have hC00 : 0 ≤ C0 := by
    have := hC0 0; simp at this; linarith [abs_nonneg (η 0)]
  set K := (1 + |s|) * (1 + |Real.sqrt s|)
  have hπpow : ∀ n : ℕ, Integrable (fun t : ℝ => (1 + |t|) ^ n) π := by
    intro n
    refine ((integrable_const (1 : ℝ)).add (hmom n)).const_mul (2 ^ n) |>.mono' ?_
      (ae_of_all _ fun t => ?_)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_add_pow_le |t| (abs_nonneg t) n
  have hγpow : ∀ n : ℕ, Integrable (fun z : ℝ => (1 + |z|) ^ n) (gaussianReal 0 1) := by
    intro n
    simpa using integrable_onepow_exp n 0 1 (by norm_num) one_pos
  have hF : Integrable (fun p : ℝ × ℝ => (η (s * p.1 + Real.sqrt s * p.2)) ^ 2) (π.prod (gaussianReal 0 1)) := by
    refine (((hπpow (2 * L0)).mul_prod (hγpow (2 * L0))).const_mul (C0 ^ 2 * K ^ (2 * L0))).mono'
      ?_ (ae_of_all _ fun p => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [Real.norm_eq_abs, abs_pow]
      have h1 := hC0 (s * p.1 + Real.sqrt s * p.2)
      have h2 : 1 + |s * p.1 + Real.sqrt s * p.2| ≤ K * ((1 + |p.1|) * (1 + |p.2|)) := by
        have hA : 1 + |s * p.1| ≤ (1 + |s|) * (1 + |p.1|) := by
          rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg p.1, mul_nonneg (abs_nonneg s) (abs_nonneg p.1)]
        have hB : 1 + |Real.sqrt s * p.2| ≤ (1 + |Real.sqrt s|) * (1 + |p.2|) := by
          rw [abs_mul]; nlinarith [abs_nonneg (Real.sqrt s), abs_nonneg p.2,
            mul_nonneg (abs_nonneg (Real.sqrt s)) (abs_nonneg p.2)]
        have hab := abs_add_le (s * p.1) (Real.sqrt s * p.2)
        have hA0 : 0 ≤ |s * p.1| := abs_nonneg _
        have hB0 : 0 ≤ |Real.sqrt s * p.2| := abs_nonneg _
        calc 1 + |s * p.1 + Real.sqrt s * p.2| ≤ (1 + |s * p.1|) * (1 + |Real.sqrt s * p.2|) := by
              nlinarith [mul_nonneg hA0 hB0]
          _ ≤ ((1 + |s|) * (1 + |p.1|)) * ((1 + |Real.sqrt s|) * (1 + |p.2|)) :=
              mul_le_mul hA hB (by positivity) (by positivity)
          _ = K * ((1 + |p.1|) * (1 + |p.2|)) := by ring
      have h3 : |η (s * p.1 + Real.sqrt s * p.2)| ≤ C0 * (K * ((1 + |p.1|) * (1 + |p.2|))) ^ L0 :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 L0) hC00)
      calc |η (s * p.1 + Real.sqrt s * p.2)| ^ 2
          ≤ (C0 * (K * ((1 + |p.1|) * (1 + |p.2|))) ^ L0) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = C0 ^ 2 * K ^ (2 * L0) * ((1 + |p.1|) ^ (2 * L0) * (1 + |p.2|) ^ (2 * L0)) :=
            sq_bound_eq _ _ _ _ _
  have hV : Integrable (fun t => ∫ z, (η (s * t + Real.sqrt s * z)) ^ 2 ∂(gaussianReal 0 1)) π :=
    hF.integral_prod_left
  -- measurability and integrability of the coefficient functions
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun t => s ^ k * (gAvg s t (iteratedDeriv k η)) ^ 2 /
      (k.factorial : ℝ)) π := by
    intro k
    have hcont : Continuous (fun p : ℝ × ℝ => iteratedDeriv k η (s * p.1 + Real.sqrt s * p.2)) :=
      (hηc.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp
        (by fun_prop)
    have hsm := hcont.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)
    exact (((hsm.measurable.pow_const 2).const_mul (s ^ k)).div_const _).aestronglyMeasurable
  have hterm : ∀ k ∈ R, Integrable (fun t => s ^ k * (gAvg s t (iteratedDeriv k η)) ^ 2 /
      (k.factorial : ℝ)) π := by
    intro k hk
    refine hV.mono' (hmeas k) (ae_of_all _ fun t => ?_)
    have hnn : ∀ i ∈ R, 0 ≤ s ^ i * (gAvg s t (iteratedDeriv i η)) ^ 2 / (i.factorial : ℝ) :=
      fun i _ => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn k hk)]
    exact (Finset.single_le_sum hnn hk).trans (key_t t)
  have hL : ∑ k ∈ R, s ^ k * aCoef π s k / (k.factorial : ℝ) =
      ∫ t, ∑ k ∈ R, s ^ k * (gAvg s t (iteratedDeriv k η)) ^ 2 / (k.factorial : ℝ) ∂π := by
    rw [integral_finsetSum R hterm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_div, integral_const_mul]; rfl
  rw [hL, integral_prod _ hF]
  exact integral_mono (integrable_finsetSum R hterm) hV key_t
