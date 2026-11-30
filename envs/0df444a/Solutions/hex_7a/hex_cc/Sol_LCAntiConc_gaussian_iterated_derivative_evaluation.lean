-- Prove2me | solution 1 for LCAntiConc.gaussian_iterated_derivative_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:15:26.55245+00:00
-- url     : https://prove2.me/submissions/faf28d85-8c33-40d9-b750-c922a7eaa3b0

import Mathlib

section -- GaussianSeed


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

def weight (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

def H (n : ℕ) : Polynomial ℝ := (hermite n).map (Int.castRingHom ℝ)

@[simp] theorem H_zero : H 0 = 1 := by simp [H]
@[simp] theorem H_one : H 1 = X := by simp [H]

theorem H_succ (n : ℕ) : H (n + 1) = X * H n - (H n).derivative := by
  simp only [H, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, derivative_map]

theorem derivative_H_succ (n : ℕ) :
    (H (n + 1)).derivative = C ((n : ℝ) + 1) * H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (H (n + 1 + 1)).derivative =
          H (n + 1) + (X * (H (n + 1)).derivative -
            ((H (n + 1)).derivative).derivative) := by
        rw [H_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul]
        ring
      _ = H (n + 1) + C ((n : ℝ) + 1) * (X * H n - (H n).derivative) := by
        rw [ih, derivative_C_mul]
        ring
      _ = C (((n + 1 : ℕ) : ℝ) + 1) * H (n + 1) := by
        rw [← H_succ n, Nat.cast_succ]
        simp only [map_add, map_one]
        ring

theorem integrable_polynomial_weight (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * weight x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    change Integrable (fun x : ℝ => p.eval x * weight x + q.eval x * weight x) at h
    simpa only [eval_add, add_mul] using h
  | monomial n c =>
    have hn : (-1 : ℝ) < (n : ℝ) := by
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) hn
    have h' : Integrable (fun x : ℝ => x ^ n * weight x) := by
      convert h using 1
      ext x
      rw [Real.rpow_natCast]
      congr 1
      unfold weight
      congr 1
      ring
    simpa only [eval_monomial, mul_assoc] using h'.const_mul c

theorem hasDerivAt_weight (x : ℝ) : HasDerivAt weight (-x * weight x) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const (2 : ℝ)).neg.exp
  change HasDerivAt weight
    (weight x * -((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1 / 2)) x at h
  convert h using 1
  ring

theorem hasDerivAt_H_weight (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (H n).eval t * weight t) (-(H (n + 1)).eval x * weight x) x := by
  have h := ((H n).hasDerivAt x).mul (hasDerivAt_weight x)
  change HasDerivAt (fun t : ℝ => (H n).eval t * weight t)
    ((H n).derivative.eval x * weight x + (H n).eval x * (-x * weight x)) x at h
  convert h using 1
  rw [H_succ, eval_sub, eval_mul, eval_X]
  ring

theorem gaussian_integrationByParts (p : Polynomial ℝ) (n : ℕ) :
    (∫ x : ℝ, p.eval x * (H (n + 1)).eval x * weight x) =
      ∫ x : ℝ, p.derivative.eval x * (H n).eval x * weight x := by
  have hu : ∀ x, HasDerivAt p.eval (p.derivative.eval x) x := fun x => p.hasDerivAt x
  have hv := hasDerivAt_H_weight n
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℝ)
    (u := p.eval) (u' := p.derivative.eval)
    (v := fun x : ℝ => (H n).eval x * weight x)
    (v' := fun x : ℝ => -(H (n + 1)).eval x * weight x)
    (fun x _ => hu x) (fun x _ => hv x)
    (by
      change Integrable (fun x : ℝ => p.eval x * (-(H (n + 1)).eval x * weight x))
      simpa only [eval_mul, eval_neg, mul_assoc] using
        integrable_polynomial_weight (p * -(H (n + 1))))
    (by
      change Integrable (fun x : ℝ => p.derivative.eval x * ((H n).eval x * weight x))
      simpa only [eval_mul, mul_assoc] using
        integrable_polynomial_weight (p.derivative * H n))
    (by
      change Integrable (fun x : ℝ => p.eval x * ((H n).eval x * weight x))
      simpa only [eval_mul, mul_assoc] using
        integrable_polynomial_weight (p * H n))
  simp only [mul_neg, neg_mul, ← mul_assoc, integral_neg] at h
  exact neg_injective h

theorem hermite_orthogonality (m n : ℕ) :
    (∫ x : ℝ, (H m).eval x * (H n).eval x * weight x) =
      if m = n then (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      simpa only [H_zero, eval_one, one_mul, Nat.factorial_zero, Nat.cast_one, ↓reduceIte] using
        (show (∫ x : ℝ, weight x) = Real.sqrt (2 * Real.pi) from by
          have hw : weight = (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
            ext x
            unfold weight
            congr 1
            ring
          rw [hw, integral_gaussian]
          congr 1
          ring_nf)
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m)]
      have h := gaussian_integrationByParts (1 : Polynomial ℝ) m
      simp only [derivative_one, eval_one, eval_zero, zero_mul, integral_zero] at h
      simpa using h
  | succ n ih =>
    rw [gaussian_integrationByParts]
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [derivative_H_succ, show (fun x : ℝ =>
        (C ((m : ℝ) + 1) * H m).eval x * (H n).eval x * weight x) =
          (fun x : ℝ => ((m : ℝ) + 1) * ((H m).eval x * (H n).eval x * weight x)) from by
            ext x
            simp only [eval_mul, eval_C]
            ring,
        integral_const_mul, ih]
      by_cases h : m = n
      · subst m
        simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring
      · rw [if_neg h, if_neg (fun ht => h (Nat.succ.inj ht)), mul_zero]

#print axioms hermite_orthogonality

end

end LogConcaveGaussian

end

section -- GaussianKernel


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem H_natDegree (n : ℕ) : (H n).natDegree = n := by
  rw [H, (hermite_monic n).natDegree_map, natDegree_hermite]

theorem H_even (n : ℕ) (x : ℝ) : (H (2 * n)).eval (-x) = (H (2 * n)).eval x := by
  rw [eval_eq_sum, eval_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_pow]
  · have hz := coeff_hermite_of_odd_add (n := 2 * n) (k := i)
      ((even_two.mul_right n).add_odd ho)
    simp only [H, coeff_map, hz, map_zero, zero_mul]

theorem H_eval_zero_step (n : ℕ) :
    (H (n + 1 + 1)).eval 0 = -((n : ℝ) + 1) * (H n).eval 0 := by
  rw [H_succ (n + 1), eval_sub, eval_mul, eval_X, zero_mul, zero_sub,
    derivative_H_succ, eval_mul, eval_C, neg_mul]

def value (k : ℕ) : ℝ := (H (2 * k)).eval 0
def fact (k : ℕ) : ℝ := ((2 * k).factorial : ℝ)
def ratio (k : ℕ) : ℝ := value k ^ 2 / fact k

theorem fact_pos (k : ℕ) : 0 < fact k := by unfold fact; positivity
theorem ratio_nonneg (k : ℕ) : 0 ≤ ratio k := by unfold ratio fact; positivity

theorem value_step (k : ℕ) : value (k + 1) = -(2 * (k : ℝ) + 1) * value k := by
  unfold value
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, H_eval_zero_step]
  push_cast
  rfl

theorem fact_step (k : ℕ) :
    fact (k + 1) = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * fact k := by
  unfold fact
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

theorem ratio_zero : ratio 0 = 1 := by simp [ratio, value, fact]

theorem ratio_step (k : ℕ) : ratio (k + 1) * (2 * (k : ℝ) + 2) = ratio k * (2 * (k : ℝ) + 1) := by
  unfold ratio
  rw [value_step, fact_step]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  field_simp [ne_of_gt (fact_pos k), show (2 * (k : ℝ) + 2) ≠ 0 by positivity,
    show (2 * (k : ℝ) + 1) ≠ 0 by positivity]

theorem ratio_square_bound (k : ℕ) : 1 ≤ ratio k ^ 2 * (4 * (k : ℝ) + 1) := by
  induction k with
  | zero => norm_num [ratio_zero]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hstep := congrArg (fun x : ℝ => x ^ 2) (ratio_step k)
    simp only [mul_pow] at hstep
    have hc : 0 < (2 * (k : ℝ) + 2) ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hc
    calc
      1 * (2 * (k : ℝ) + 2) ^ 2 ≤
          (ratio k ^ 2 * (4 * (k : ℝ) + 1)) * (2 * (k : ℝ) + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right ih hc.le
      _ ≤ (ratio k ^ 2 * (2 * (k : ℝ) + 1) ^ 2) * (4 * (k : ℝ) + 5) := by
        have hd : (2 * (k : ℝ) + 1) ^ 2 * (4 * (k : ℝ) + 5) =
            (4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 + 1 := by ring
        rw [mul_assoc, mul_assoc, hd, mul_add]
        exact le_add_of_nonneg_right (by simpa only [mul_one] using sq_nonneg (ratio k))
      _ = (ratio (k + 1) ^ 2 * (4 * ((k + 1 : ℕ) : ℝ) + 1)) *
          (2 * (k : ℝ) + 2) ^ 2 := by
        rw [← hstep, Nat.cast_succ]
        ring

def kernelValue (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), ratio i

theorem kernelValue_eq (k : ℕ) : kernelValue k = (2 * (k : ℝ) + 1) * ratio k := by
  induction k with
  | zero => simp [kernelValue, ratio_zero]
  | succ k ih =>
    rw [kernelValue, Finset.sum_range_succ]
    change kernelValue k + ratio (k + 1) = _
    rw [ih, Nat.cast_succ]
    linarith [ratio_step k]

theorem kernelValue_nonneg (k : ℕ) : 0 ≤ kernelValue k :=
  Finset.sum_nonneg (fun i _ => ratio_nonneg i)

theorem kernelValue_bound (k : ℕ) :
    Real.sqrt (2 * (k : ℝ) + 1) / 2 ≤ kernelValue k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : Real.sqrt (2 * (k : ℝ) + 1) ^ 2 = 2 * (k : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hsq : (2 * (k : ℝ) + 1) ≤ 4 * kernelValue k ^ 2 := by
    rw [kernelValue_eq, mul_pow]
    have hdiff : (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1) ≤
        4 * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    calc
      (2 * (k : ℝ) + 1) ≤
          (2 * (k : ℝ) + 1) * (ratio k ^ 2 * (4 * (k : ℝ) + 1)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ratio_square_bound k)
          (show 0 ≤ 2 * (k : ℝ) + 1 by positivity)
      _ = ((2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1)) * ratio k ^ 2 := by ring
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hdiff (sq_nonneg (ratio k))
  have hsq' : (Real.sqrt (2 * (k : ℝ) + 1) / 2) ^ 2 ≤ kernelValue k ^ 2 := by
    rw [div_pow, hs]
    nlinarith
  exact (sq_le_sq₀ (by positivity) (kernelValue_nonneg k)).mp hsq'

theorem kernelValue_pos (k : ℕ) : 0 < kernelValue k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact lt_of_lt_of_le (by positivity) (kernelValue_bound k)

def kernelTerm (k : ℕ) : Polynomial ℝ := C (value k / fact k) * H (2 * k)
def kernel (k : ℕ) : Polynomial ℝ := ∑ i ∈ Finset.range (k + 1), kernelTerm i

theorem kernel_eval_zero (k : ℕ) : (kernel k).eval 0 = kernelValue k := by
  rw [kernel, eval_finsetSum, kernelValue]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [kernelTerm, eval_mul, eval_C, ratio]
  change value i / fact i * value i = _
  ring

theorem kernel_even (k : ℕ) (x : ℝ) : (kernel k).eval (-x) = (kernel k).eval x := by
  simp only [kernel, eval_finsetSum, kernelTerm, eval_mul, eval_C, H_even]

theorem kernel_natDegree (k : ℕ) : (kernel k).natDegree ≤ 2 * k := by
  rw [kernel]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  unfold kernelTerm
  apply natDegree_mul_le.trans
  simp only [natDegree_C, zero_add, H_natDegree]
  have hi' := Finset.mem_range.mp hi
  omega

def inner (p q : Polynomial ℝ) : ℝ := ∫ x : ℝ, p.eval x * q.eval x * weight x

theorem inner_add_left (p q r : Polynomial ℝ) : inner (p + q) r = inner p r + inner q r := by
  have hp : Integrable (fun x : ℝ => p.eval x * r.eval x * weight x) := by
    simpa only [eval_mul] using integrable_polynomial_weight (p * r)
  have hq : Integrable (fun x : ℝ => q.eval x * r.eval x * weight x) := by
    simpa only [eval_mul] using integrable_polynomial_weight (q * r)
  unfold inner
  simp only [eval_add, add_mul, integral_add hp hq]

theorem inner_comm (p q : Polynomial ℝ) : inner p q = inner q p := by
  unfold inner
  simp only [mul_comm (p.eval _) (q.eval _)]

theorem inner_const_mul_left (c : ℝ) (p q : Polynomial ℝ) :
    inner (C c * p) q = c * inner p q := by
  unfold inner
  simp only [eval_mul, eval_C, mul_assoc, integral_const_mul]

theorem inner_sum_left (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (q : Polynomial ℝ) :
    inner (∑ i ∈ s, f i) q = ∑ i ∈ s, inner (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, inner_add_left, ih]

theorem inner_sum_right (p : Polynomial ℝ) (s : Finset ℕ) (f : ℕ → Polynomial ℝ) :
    inner p (∑ i ∈ s, f i) = ∑ i ∈ s, inner p (f i) := by
  rw [inner_comm, inner_sum_left]
  exact Finset.sum_congr rfl (fun i _ => inner_comm _ _)

theorem kernelTerm_inner (i j : ℕ) :
    inner (kernelTerm i) (kernelTerm j) =
      if i = j then ratio i * Real.sqrt (2 * Real.pi) else 0 := by
  rw [kernelTerm, kernelTerm, inner_const_mul_left, inner_comm (H (2 * i)),
    inner_const_mul_left, inner]
  rw [hermite_orthogonality]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    unfold ratio fact
    have hn : (((2 * i).factorial : ℕ) : ℝ) ≠ 0 := ne_of_gt (fact_pos i)
    field_simp
  · rw [if_neg h, if_neg (show 2 * j ≠ 2 * i by omega), mul_zero, mul_zero]

theorem kernel_inner (k : ℕ) :
    inner (kernel k) (kernel k) = kernelValue k * Real.sqrt (2 * Real.pi) := by
  rw [kernel, inner_sum_left, kernelValue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum_right]
  simp only [kernelTerm_inner]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j hj hji
    rw [if_neg hji.symm]
  · exact fun h => (h hi).elim

def seed (k : ℕ) : Polynomial ℝ := C (kernelValue k)⁻¹ * kernel k

theorem seed_eval_zero (k : ℕ) : (seed k).eval 0 = 1 := by
  rw [seed, eval_mul, eval_C, kernel_eval_zero, inv_mul_cancel₀ (kernelValue_pos k).ne']

theorem seed_even (k : ℕ) (x : ℝ) : (seed k).eval (-x) = (seed k).eval x := by
  simp only [seed, eval_mul, eval_C, kernel_even]

theorem seed_natDegree (k : ℕ) : (seed k).natDegree ≤ 2 * k := by
  rw [seed]
  apply natDegree_mul_le.trans
  simpa only [natDegree_C, zero_add] using kernel_natDegree k

theorem seed_integral (k : ℕ) :
    (∫ x : ℝ, (seed k).eval x ^ 2 * weight x) = Real.sqrt (2 * Real.pi) / kernelValue k := by
  simp_rw [sq]
  change inner (seed k) (seed k) = _
  rw [seed, inner_const_mul_left, inner_comm (kernel k), inner_const_mul_left,
    kernel_inner]
  field_simp [(kernelValue_pos k).ne']

#print axioms kernel_inner
#print axioms seed_integral

end

end LogConcaveGaussian

end

section -- GaussianDerivative


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem exists_H_expansion (N : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ N) :
    ∃ c : ℕ → ℝ, p = ∑ i ∈ Finset.range (N + 1), C (c i) * H i := by
  induction N generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    simpa only [Nat.zero_add, Finset.sum_range_one, H_zero, mul_one] using
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ N ih =>
    let a := p.coeff (N + 1)
    let q := p - C a * H (N + 1)
    have hq : q.natDegree ≤ N := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h | h
      · subst i
        have hlead : (H (N + 1)).coeff (N + 1) = 1 := by
          simp only [H, coeff_map, coeff_hermite_self, map_one]
        simp only [q, coeff_sub, coeff_C_mul, hlead, mul_one, a, sub_self]
      · have hlead : (H (N + 1)).coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rwa [H_natDegree])
        simp only [q, coeff_sub, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (hp.trans_lt h), hlead, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih q hq
    let d := fun i : ℕ => if i = N + 1 then a else c i
    refine ⟨d, ?_⟩
    rw [Finset.sum_range_succ]
    have hd : (∑ i ∈ Finset.range (N + 1), C (d i) * H i) =
        ∑ i ∈ Finset.range (N + 1), C (c i) * H i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [d, if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
    rw [hd, ← hc]
    simp [d, q]

theorem inner_const_mul_const_mul (a b : ℝ) (p q : Polynomial ℝ) :
    inner (C a * p) (C b * q) = a * (b * inner p q) := by
  rw [inner_const_mul_left, inner_comm p, inner_const_mul_left, inner_comm q p]

def hermiteNorm (n : ℕ) : ℝ := (n.factorial : ℝ) * Real.sqrt (2 * Real.pi)

theorem H_diag (i j : ℕ) :
    inner (H i) (H j) = if i = j then hermiteNorm i else 0 := by
  unfold inner hermiteNorm
  rw [hermite_orthogonality]
  split <;> simp_all

theorem H_derivative_diag (i j : ℕ) :
    inner (H i).derivative (H j).derivative =
      if i = j then (i : ℝ) * hermiteNorm i else 0 := by
  cases i <;> cases j
  case zero.zero => simp [inner]
  case zero.succ j => simp [inner]
  case succ.zero i => simp [inner]
  case succ.succ i j =>
    rw [derivative_H_succ, derivative_H_succ, inner_const_mul_const_mul, H_diag]
    by_cases h : i = j
    · subst j
      simp only [ite_true, hermiteNorm, Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul]
      ring
    · rw [if_neg h, if_neg (fun hj => h (Nat.succ.inj hj)), mul_zero, mul_zero]

theorem inner_sum_diagonal (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (d : ℕ → ℝ)
    (h : ∀ i j, inner (f i) (f j) = if i = j then d i else 0) :
    inner (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∑ i ∈ s, d i := by
  rw [inner_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum_right]
  simp only [h]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j hj hji
    rw [if_neg hji.symm]
  · exact fun hni => (hni hi).elim

theorem gaussian_derivative_energy (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N) :
    inner p.derivative p.derivative ≤ (N : ℝ) * inner p p := by
  obtain ⟨c, hc⟩ := exists_H_expansion N p hp
  let f := fun i : ℕ => C (c i) * H i
  let g := fun i : ℕ => C (c i) * (H i).derivative
  let s := Finset.range (N + 1)
  have hbase : inner p p = ∑ i ∈ s, c i ^ 2 * hermiteNorm i := by
    rw [hc]
    change inner (∑ i ∈ s, f i) (∑ i ∈ s, f i) = _
    apply inner_sum_diagonal
    intro i j
    dsimp only [f]
    rw [inner_const_mul_const_mul, H_diag]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · simp only [if_neg h, mul_zero]
  have hd : inner p.derivative p.derivative = ∑ i ∈ s, (i : ℝ) * (c i ^ 2 * hermiteNorm i) := by
    have hsum : p.derivative = ∑ i ∈ s, g i := by
      rw [hc]
      simp only [s, g, map_sum, derivative_C_mul]
    rw [hsum]
    apply inner_sum_diagonal
    intro i j
    dsimp only [g]
    rw [inner_const_mul_const_mul, H_derivative_diag]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · simp only [if_neg h, mul_zero]
  rw [hbase, hd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hiN)
  unfold hermiteNorm
  positivity

#print axioms gaussian_derivative_energy

end

end LogConcaveGaussian

end

section -- GaussianSobolev


open MeasureTheory Polynomial Set
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

def gaussianSlope (p : Polynomial ℝ) : Polynomial ℝ :=
  p.derivative - C (1 / 2 : ℝ) * X * p

theorem gaussianSlope_eval (p : Polynomial ℝ) (x : ℝ) :
    (gaussianSlope p).eval x = p.derivative.eval x - x / 2 * p.eval x := by
  simp only [gaussianSlope, eval_sub, eval_mul, eval_C, eval_X]
  ring

theorem integrable_sq_weight (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x ^ 2 * weight x) := by
  have hshow : (fun x : ℝ => p.eval x ^ 2 * weight x) =
      (fun x : ℝ => (p ^ 2).eval x * weight x) := by
    funext x
    rw [eval_pow]
  rw [hshow]
  exact integrable_polynomial_weight (p ^ 2)

theorem inner_eq_integral_sq (p : Polynomial ℝ) :
    inner p p = ∫ x : ℝ, p.eval x ^ 2 * weight x := by
  simp only [inner, sq]

theorem hasDerivAt_gaussian_sq (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval t ^ 2 * weight t)
      (2 * p.eval x * (gaussianSlope p).eval x * weight x) x := by
  have h := ((p.hasDerivAt x).pow 2).mul (hasDerivAt_weight x)
  change HasDerivAt (fun t : ℝ => p.eval t ^ 2 * weight t)
    ((2 : ℝ) * p.eval x ^ (2 - 1 : ℕ) * p.derivative.eval x * weight x +
      p.eval x ^ 2 * (-x * weight x)) x at h
  convert h using 1
  rw [gaussianSlope_eval]
  ring

theorem inner_self_nonneg (p : Polynomial ℝ) : 0 ≤ inner p p := by
  rw [inner_eq_integral_sq]
  apply integral_nonneg
  intro x
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem gaussian_pointwise_from_energy (p : Polynomial ℝ) (b : ℝ) (hb : 0 < b) (t : ℝ) :
    p.eval t ^ 2 * weight t ≤ b * inner p p + b⁻¹ * inner (gaussianSlope p) (gaussianSlope p) := by
  let f : ℝ → ℝ := fun x => p.eval x ^ 2 * weight x
  let f' : ℝ → ℝ := fun x => 2 * p.eval x * (gaussianSlope p).eval x * weight x
  let g : ℝ → ℝ := fun x => (gaussianSlope p).eval x ^ 2 * weight x
  have hf : Integrable f := integrable_sq_weight p
  have hf' : Integrable f' := by
    simpa only [f', eval_mul, eval_C] using
      integrable_polynomial_weight (C (2 : ℝ) * p * gaussianSlope p)
  have hg : Integrable g := integrable_sq_weight _
  have hD (x : ℝ) : HasDerivAt f (f' x) x := hasDerivAt_gaussian_sq p x
  have hzero := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := t)
    (fun x _ => hD x) hf'.integrableOn hf.integrableOn
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
    (fun x _ => hD x) hf'.integrableOn hzero
  have hfg : Integrable (fun x : ℝ => b * f x + b⁻¹ * g x) := by
    exact (hf.const_mul b).add (hg.const_mul b⁻¹)
  have hmajor (x : ℝ) : f' x ≤ b * f x + b⁻¹ * g x := by
    have h : 2 * p.eval x * (gaussianSlope p).eval x ≤
        b * p.eval x ^ 2 + b⁻¹ * (gaussianSlope p).eval x ^ 2 := by
      apply le_of_mul_le_mul_left _ hb
      rw [mul_add, ← mul_assoc b b⁻¹, mul_inv_cancel₀ hb.ne', one_mul]
      nlinarith only [sq_nonneg (b * p.eval x - (gaussianSlope p).eval x)]
    calc
      f' x ≤ (b * p.eval x ^ 2 + b⁻¹ * (gaussianSlope p).eval x ^ 2) * weight x :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by dsimp only [f, g]; ring
  have h1 : (∫ x in Iic t, f' x) ≤ ∫ x in Iic t, b * f x + b⁻¹ * g x :=
    integral_mono hf'.integrableOn hfg.integrableOn hmajor
  have h2 : (∫ x in Iic t, b * f x + b⁻¹ * g x) ≤ ∫ x, b * f x + b⁻¹ * g x :=
    setIntegral_le_integral hfg (Filter.Eventually.of_forall fun x => by
      dsimp only [f, g]
      unfold weight
      positivity)
  calc
    f t = ∫ x in Iic t, f' x := (sub_zero (f t)).symm.trans hFTC.symm
    _ ≤ ∫ x in Iic t, b * f x + b⁻¹ * g x := h1
    _ ≤ ∫ x, b * f x + b⁻¹ * g x := h2
    _ = _ := by
      rw [integral_add (hf.const_mul b) (hg.const_mul b⁻¹), integral_const_mul, integral_const_mul,
        inner_eq_integral_sq, inner_eq_integral_sq]

theorem gaussianSlope_energy (p : Polynomial ℝ) :
    inner (gaussianSlope p) (gaussianSlope p) ≤ inner p.derivative p.derivative + inner p p / 2 := by
  let f : ℝ → ℝ := fun x => x * p.eval x ^ 2 * weight x
  let f' : ℝ → ℝ := fun x =>
    (p.eval x ^ 2 + 2 * x * p.eval x * p.derivative.eval x - x ^ 2 * p.eval x ^ 2) * weight x
  have hf : Integrable f := by
    have hshow : f = (fun x : ℝ => (X * p ^ 2).eval x * weight x) := by
      funext x
      simp only [f, eval_mul, eval_pow, eval_X]
    rw [hshow]
    exact integrable_polynomial_weight _
  have hf' : Integrable f' := by
    have hshow : f' = (fun x : ℝ =>
        (p ^ 2 + C (2 : ℝ) * X * p * p.derivative - X ^ 2 * p ^ 2).eval x * weight x) := by
      funext x
      simp only [f', eval_mul, eval_pow, eval_X, eval_C, eval_add, eval_sub]
    rw [hshow]
    exact integrable_polynomial_weight _
  have hD (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := ((hasDerivAt_id x).mul ((p.hasDerivAt x).pow 2)).mul (hasDerivAt_weight x)
    change HasDerivAt f
      ((1 * p.eval x ^ 2 + x * ((2 : ℝ) * p.eval x ^ (2 - 1 : ℕ) * p.derivative.eval x)) * weight x +
        x * p.eval x ^ 2 * (-x * weight x)) x at h
    convert h using 1
    dsimp only [f']
    ring
  have hint := integral_eq_zero_of_hasDerivAt_of_integrable hD hf' hf
  let g : ℝ → ℝ := fun x => (gaussianSlope p).eval x ^ 2 * weight x
  let u : ℝ → ℝ := fun x => p.derivative.eval x ^ 2 * weight x
  let v : ℝ → ℝ := fun x => p.eval x ^ 2 * weight x
  have hg : Integrable g := integrable_sq_weight _
  have hu : Integrable u := integrable_sq_weight _
  have hv : Integrable v := integrable_sq_weight _
  have huv : Integrable (fun x => u x + (2 : ℝ)⁻¹ * v x) :=
    hu.add (hv.const_mul _)
  have huvf : Integrable (fun x => u x + (2 : ℝ)⁻¹ * v x - (2 : ℝ)⁻¹ * f' x) :=
    huv.sub (hf'.const_mul _)
  have hInt : (∫ x, u x + (2 : ℝ)⁻¹ * v x - (2 : ℝ)⁻¹ * f' x) =
      inner p.derivative p.derivative + inner p p / 2 := by
    rw [integral_sub huv (hf'.const_mul _), integral_add hu (hv.const_mul _),
      integral_const_mul, integral_const_mul, hint, inner_eq_integral_sq, inner_eq_integral_sq]
    change (∫ x, u x) + (2 : ℝ)⁻¹ * (∫ x, v x) - (2 : ℝ)⁻¹ * 0 =
      (∫ x, u x) + (∫ x, v x) / 2
    ring_nf
  rw [← hInt, inner_eq_integral_sq]
  apply integral_mono hg huvf
  intro x
  dsimp only [g, u, v, f']
  rw [gaussianSlope_eval]
  have h := mul_nonneg (sq_nonneg (x * p.eval x)) (Real.exp_pos (-(x ^ 2 / 2))).le
  change 0 ≤ (x * p.eval x) ^ 2 * weight x at h
  linarith only [show
    (p.derivative.eval x ^ 2 * weight x + (2 : ℝ)⁻¹ * (p.eval x ^ 2 * weight x) -
          (2 : ℝ)⁻¹ * ((p.eval x ^ 2 + 2 * x * p.eval x * p.derivative.eval x -
            x ^ 2 * p.eval x ^ 2) * weight x)) -
      (p.derivative.eval x - x / 2 * p.eval x) ^ 2 * weight x =
      (1 / 4 : ℝ) * ((x * p.eval x) ^ 2 * weight x) by ring, h]

#print axioms gaussian_pointwise_from_energy
#print axioms gaussianSlope_energy

end

end LogConcaveGaussian

end

section -- GaussianEvaluation


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem gaussian_polynomial_evaluation (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N)
    (t : ℝ) : p.eval t ^ 2 * weight t ≤ 2 * Real.sqrt ((N : ℝ) + 1) * inner p p := by
  let b := Real.sqrt ((N : ℝ) + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb2 : b ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hp' := gaussian_derivative_energy p N hp
  have hE : inner (gaussianSlope p) (gaussianSlope p) ≤ b ^ 2 * inner p p := by
    have h₀ := inner_self_nonneg p
    calc
      _ ≤ inner p.derivative p.derivative + inner p p / 2 := gaussianSlope_energy p
      _ ≤ (N : ℝ) * inner p p + inner p p / 2 := add_le_add hp' le_rfl
      _ ≤ b ^ 2 * inner p p := by rw [hb2]; linarith
  calc
    _ ≤ b * inner p p + b⁻¹ * inner (gaussianSlope p) (gaussianSlope p) :=
      gaussian_pointwise_from_energy p b hb t
    _ ≤ b * inner p p + b⁻¹ * (b ^ 2 * inner p p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hb.le))
    _ = 2 * b * inner p p := by
      field_simp [hb.ne']
      <;> ring

theorem iterated_derivative_natDegree_le (p : Polynomial ℝ) (r : ℕ) :
    ((⇑Polynomial.derivative)^[r] p).natDegree ≤ p.natDegree := by
  induction r with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (((⇑Polynomial.derivative)^[n] p).natDegree_derivative_le.trans (Nat.sub_le _ _)).trans ih

theorem gaussian_iterated_derivative_energy (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N)
    (r : ℕ) :
    inner ((⇑Polynomial.derivative)^[r] p) ((⇑Polynomial.derivative)^[r] p) ≤
      ((N : ℝ) + 1) ^ r * inner p p := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hd := (iterated_derivative_natDegree_le p n).trans hp
    calc
      _ ≤ (N : ℝ) * inner ((⇑Polynomial.derivative)^[n] p) ((⇑Polynomial.derivative)^[n] p) :=
        gaussian_derivative_energy _ N hd
      _ ≤ ((N : ℝ) + 1) * inner ((⇑Polynomial.derivative)^[n] p) ((⇑Polynomial.derivative)^[n] p) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inner_self_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem gaussian_iterated_derivative_evaluation (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N)
    (r : ℕ) (t : ℝ) :
    ((⇑Polynomial.derivative)^[r] p).eval t ^ 2 * weight t ≤
      2 * Real.sqrt ((N : ℝ) + 1) * (((N : ℝ) + 1) ^ r * inner p p) := by
  have hd := (iterated_derivative_natDegree_le p r).trans hp
  exact (gaussian_polynomial_evaluation _ N hd t).trans
    (mul_le_mul_of_nonneg_left (gaussian_iterated_derivative_energy p N hp r) (by positivity))

#print axioms gaussian_polynomial_evaluation
#print axioms gaussian_iterated_derivative_evaluation

end

end LogConcaveGaussian

end

open MeasureTheory

theorem solution     (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N) (r : ℕ) (t : ℝ) :
    ((⇑Polynomial.derivative)^[r] p).eval t ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤
      2 * Real.sqrt ((N : ℝ) + 1) *
        (((N : ℝ) + 1) ^ r * (∫ x : ℝ, p.eval x ^ 2 * Real.exp (-(x ^ 2 / 2)))) := by
  simpa only [LogConcaveGaussian.weight, LogConcaveGaussian.inner_eq_integral_sq] using
    (@LogConcaveGaussian.gaussian_iterated_derivative_evaluation p N hp r t)
