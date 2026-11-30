-- Prove2me | solution 1 for AMPLowDeg.RankOne.herm_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:37.001339+00:00
-- url     : https://prove2.me/submissions/01e01138-03f6-42aa-9b60-91800892963b

import Mathlib
import Definitions.hex_63.hex_42.Def_AMPLowDeg_RankOne_Cumulant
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

/-- A polynomial times a continuous function bounded by `C exp(C|y|^a)` is Gaussian-integrable. -/
lemma integrable_poly_mul (p : Polynomial ℝ) (g : ℝ → ℝ) (hg : Continuous g) (C a : ℝ)
    (ha : a < 2) (ha0 : 0 < a) (hgb : ∀ y, |g y| ≤ C * Real.exp (C * |y| ^ a)) :
    Integrable (fun y => p.eval y * g y) (gaussianReal 0 1) := by
  obtain ⟨K, hK⟩ := poly_bound p
  refine ((integrable_onepow_exp p.natDegree C a ha ha0).const_mul (K * C)).mono' ?_
    (ae_of_all _ fun y => ?_)
  · exact (p.continuous.mul hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := hK y
    have h2 := hgb y
    have h3 : 0 ≤ |g y| := abs_nonneg _
    have h4 : 0 ≤ |p.eval y| := abs_nonneg _
    have h5 : 0 ≤ (1 + |y|) ^ p.natDegree := by positivity
    calc |p.eval y| * |g y| ≤ (K * (1 + |y|) ^ p.natDegree) * (C * Real.exp (C * |y| ^ a)) :=
          mul_le_mul h1 h2 h3 (h4.trans h1)
      _ = K * C * ((1 + |y|) ^ p.natDegree * Real.exp (C * |y| ^ a)) := by ring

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

end AMPLD_FD

open AMPLowDeg.RankOne AMPLD_FD
open Classical

theorem solution (j k : ℕ) :
    ∫ y, hermNorm j y * hermNorm k y ∂(gaussianReal 0 1) = if j = k then 1 else 0 := by
  have hn : ∀ m y, hermNorm m y = (He m).eval y / Real.sqrt (m.factorial) := fun m y => rfl
  have key : ∀ j k : ℕ, j ≤ k →
      ∫ y, hermNorm j y * hermNorm k y ∂(gaussianReal 0 1) = if j = k then 1 else 0 := by
    intro j k hjk
    have e : (fun y => hermNorm j y * hermNorm k y) = fun y =>
        (1 / (Real.sqrt (j.factorial) * Real.sqrt (k.factorial))) *
          ((He k).eval y * (He j).eval y) := by
      funext y; rw [hn, hn]; ring
    rw [e, integral_const_mul, He_inner_le hjk]
    split_ifs with h
    · subst h
      have hpos : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      rw [Real.mul_self_sqrt hpos.le]; field_simp
    · simp
  rcases le_total j k with h | h
  · exact key j k h
  · have := key k j h
    rw [show (fun y => hermNorm j y * hermNorm k y) = fun y => hermNorm k y * hermNorm j y from
      funext fun y => mul_comm _ _, this]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
