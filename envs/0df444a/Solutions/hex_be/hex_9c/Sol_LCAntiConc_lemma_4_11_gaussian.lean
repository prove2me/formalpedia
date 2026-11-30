-- Prove2me | solution 1 for LCAntiConc.lemma_4_11_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T10:18:00.065615+00:00
-- url     : https://prove2.me/submissions/b0d90a7e-6a5a-42bf-9469-44baf978643e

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

section -- GaussianBoundedSquare


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

private theorem abs_mul_weight_le {x y w m b : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hx : x ^ 2 * w ≤ m) (hy : y ^ 2 * w ≤ m * b ^ 2) :
    |x * y| * w ≤ m * b := by
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hm hb)).mp
  calc
    (|x * y| * w) ^ 2 = (x ^ 2 * w) * (y ^ 2 * w) := by
      rw [mul_pow, sq_abs]
      ring
    _ ≤ m * (m * b ^ 2) :=
      mul_le_mul hx hy (mul_nonneg (sq_nonneg _) hw) hm
    _ = (m * b) ^ 2 := by ring

private theorem eval_square_derivative (p : ℝ[X]) (t : ℝ) :
    (derivative ((C (2 : ℝ) * p) ^ 2)).eval t = 8 * (p.eval t * p.derivative.eval t) := by
  simp only [sq, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul, eval_C]
  ring

private theorem eval_square_second (p : ℝ[X]) (t : ℝ) :
    (derivative (derivative ((C (2 : ℝ) * p) ^ 2))).eval t =
      8 * ((p.derivative.eval t) ^ 2 + p.eval t * p.derivative.derivative.eval t) := by
  simp only [sq, derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, eval_add, eval_mul, eval_C]
  ring

theorem gaussian_standard_square_bounds (k : ℕ) :
    let B := Real.sqrt (2 * (k : ℝ) + 1)
    let A := 64 * Real.sqrt (2 * Real.pi)
    ∃ q : Polynomial ℝ,
      (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
      (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ q.eval 0 = 4 ∧
      q.natDegree ≤ 2 * (2 * k) ∧
      (∫ t, q.eval t * weight t) ≤ A / B ∧
      (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| * weight t ≤ A * B ^ r) := by
  let p := seed k
  let q := (C (2 : ℝ) * p) ^ 2
  let b := Real.sqrt (2 * (k : ℝ) + 1)
  let m := 4 * Real.sqrt (2 * Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hb2 : b ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hbcast : ((2 * k : ℕ) : ℝ) + 1 = b ^ 2 := by rw [hb2]; push_cast; rfl
  have hnorm : inner p p = Real.sqrt (2 * Real.pi) / kernelValue k := by
    rw [inner_eq_integral_sq]
    exact seed_integral k
  have hnorm_le : inner p p ≤ (m / 2) / b := by
    rw [hnorm]
    have hK := kernelValue_bound k
    change b / 2 ≤ kernelValue k at hK
    have hhalf : 0 < b / 2 := by positivity
    calc
      _ ≤ Real.sqrt (2 * Real.pi) / (b / 2) :=
        (div_le_div_iff_of_pos_left (by positivity) (kernelValue_pos k) hhalf).mpr hK
      _ = _ := by dsimp [m]; field_simp; ring
  have p_bound (r : ℕ) (t : ℝ) :
      ((⇑Polynomial.derivative)^[r] p).eval t ^ 2 * weight t ≤ m * (b ^ 2) ^ r := by
    have hp := gaussian_iterated_derivative_evaluation p (2 * k) (seed_natDegree k) r t
    rw [hbcast, Real.sqrt_sq hb.le] at hp
    refine hp.trans ?_
    calc
      2 * b * ((b ^ 2) ^ r * inner p p) ≤ 2 * b * ((b ^ 2) ^ r * (m / 2 / b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le (by positivity)) (by positivity)
      _ = _ := by field_simp
  let A := 64 * Real.sqrt (2 * Real.pi)
  have hAm : A = 16 * m := by dsimp [A, m]; ring
  have evalq (t : ℝ) : q.eval t = 4 * p.eval t ^ 2 := by
    simp only [q, eval_pow, eval_mul, eval_C]
    ring
  change ∃ q' : Polynomial ℝ, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨q, ⟨C 2 * p, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [eval_mul, eval_C, p, seed_even]
  · intro t
    rw [evalq, evalq]
    unfold p
    rw [seed_even]
  · intro t
    rw [evalq]
    positivity
  · rw [evalq, show p.eval 0 = 1 from seed_eval_zero k]
    norm_num
  · apply natDegree_pow_le.trans
    apply Nat.mul_le_mul_left
    apply natDegree_mul_le.trans
    simpa only [natDegree_C, zero_add] using seed_natDegree k
  · have heq : (fun t : ℝ => q.eval t * weight t) = fun t => 4 * (p.eval t ^ 2 * weight t) := by
      funext t
      rw [evalq, mul_assoc]
    rw [heq, integral_const_mul, ← inner_eq_integral_sq]
    calc
      _ ≤ 4 * ((m / 2) / b) :=
        mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
      _ ≤ _ := by
        change 4 * (m / 2 / b) ≤ A / b
        rw [hAm]
        apply (le_div_iff₀ hb).mpr
        rw [show 4 * (m / 2 / b) * b = 2 * m by field_simp; ring]
        linarith
  · intro r hr t
    have h₀ : p.eval t ^ 2 * weight t ≤ m := by
      simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using p_bound 0 t
    have h₁ : p.derivative.eval t ^ 2 * weight t ≤ m * b ^ 2 := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, pow_one] using p_bound 1 t
    have h₂ : p.derivative.derivative.eval t ^ 2 * weight t ≤ m * (b ^ 2) ^ 2 := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using p_bound 2 t
    have hw : 0 ≤ weight t := (Real.exp_pos _).le
    have pair₁ := abs_mul_weight_le hw hm.le hb.le h₀ h₁
    have pair₂ := abs_mul_weight_le hw hm.le (sq_nonneg b) h₀ h₂
    interval_cases r
    · simp only [Function.iterate_zero_apply, evalq, abs_of_nonneg (by positivity : 0 ≤ 4 * p.eval t ^ 2),
        mul_assoc, pow_zero, mul_one]
      change 4 * (p.eval t ^ 2 * weight t) ≤ A
      rw [hAm]
      linarith
    · change |(derivative q).eval t| * weight t ≤ A * b ^ 1
      rw [show (derivative q).eval t = 8 * (p.eval t * p.derivative.eval t) from
        eval_square_derivative p t, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        mul_assoc, pow_one, hAm]
      linarith only [pair₁, mul_nonneg hm.le hb.le]
    · change |(derivative (derivative q)).eval t| * weight t ≤ A * b ^ 2
      rw [show (derivative (derivative q)).eval t =
          8 * (p.derivative.eval t ^ 2 + p.eval t * p.derivative.derivative.eval t) from
        eval_square_second p t, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        mul_assoc, hAm]
      have hadd := mul_le_mul_of_nonneg_right
        (abs_add_le (p.derivative.eval t ^ 2) (p.eval t * p.derivative.derivative.eval t))
        (Real.exp_pos (-(t ^ 2 / 2))).le
      rw [← show weight t = Real.exp (-(t ^ 2 / 2)) from rfl, add_mul,
        abs_of_nonneg (sq_nonneg (p.derivative.eval t))] at hadd
      linarith only [h₁, pair₂, hadd]

#print axioms gaussian_standard_square_bounds

end

end LogConcaveGaussian

end

section -- GaussianSquareScale


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem derivative_dilate (p : Polynomial ℝ) (b : ℝ) :
    derivative (p.comp (C b * X)) = C b * (p.derivative.comp (C b * X)) := by
  rw [derivative_comp, derivative_C_mul_X]

theorem iterated_derivative_dilate (p : Polynomial ℝ) (b : ℝ) (r : ℕ) :
    (⇑Polynomial.derivative)^[r] (p.comp (C b * X)) =
      C (b ^ r) * (((⇑Polynomial.derivative)^[r] p).comp (C b * X)) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul,
      derivative_dilate, ← mul_assoc, ← map_mul, pow_succ]

theorem natDegree_dilate_le (p : Polynomial ℝ) (b : ℝ) :
    (p.comp (C b * X)).natDegree ≤ p.natDegree := by
  apply natDegree_comp_le.trans
  have hlin : (C b * (X : Polynomial ℝ)).natDegree ≤ 1 := by
    simpa only [natDegree_C, zero_add, natDegree_X] using
      (natDegree_mul_le : (C b * (X : Polynomial ℝ)).natDegree ≤ _)
  simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree hlin

def gaussianSquareConstant : ℝ := 128 * Real.sqrt (2 * Real.pi)

theorem gaussianSquareConstant_pos : 0 < gaussianSquareConstant := by
  unfold gaussianSquareConstant
  positivity

theorem gaussian_scaled_square_bounds (a : ℝ) (ha : 0 < a) (k : ℕ) :
    let B := Real.sqrt (a * (2 * (k : ℝ) + 1))
    let A := gaussianSquareConstant
    ∃ q : Polynomial ℝ,
      (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
      (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ q.eval 0 = 4 ∧
      q.natDegree ≤ 2 * (2 * k) ∧
      (∫ t, q.eval t * Real.exp (-a * t ^ 2)) ≤ A / B ∧
      (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| *
        Real.exp (-a * t ^ 2) ≤ A * B ^ r) := by
  obtain ⟨q, ⟨p, hp, hpq⟩, hqe, hqnn, hq0, hqdeg, hqint, hqd⟩ :=
    gaussian_standard_square_bounds k
  let b := Real.sqrt (2 * a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb2 : b ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  let B₀ := Real.sqrt (2 * (k : ℝ) + 1)
  let B := Real.sqrt (a * (2 * (k : ℝ) + 1))
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let A := 64 * Real.sqrt (2 * Real.pi)
  have hA : 0 < A := by dsimp [A]; positivity
  have haA : gaussianSquareConstant = 2 * A := by dsimp [gaussianSquareConstant, A]; ring
  have hbB : b * B₀ = Real.sqrt 2 * B := by
    dsimp [B₀, B, b]
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_mul ha.le]
    ring
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2lo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2hi : Real.sqrt (2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  let Q := q.comp (C b * X)
  have hQ (t : ℝ) : Q.eval t = q.eval (b * t) := by
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X]
  have w (t : ℝ) : Real.exp (-a * t ^ 2) = weight (b * t) := by
    simp only [weight, mul_pow, hb2]
    congr 1
    ring
  dsimp only
  refine ⟨Q, ⟨p.comp (C b * X), ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simpa only [eval_comp, eval_mul, eval_C, eval_X, mul_neg] using hp (b * t)
  · simp only [Q, hpq, pow_comp]
  · intro t
    simpa only [hQ, mul_neg] using hqe (b * t)
  · intro t
    simpa only [hQ] using hqnn (b * t)
  · simpa only [hQ, mul_zero] using hq0
  · exact (natDegree_dilate_le q b).trans hqdeg
  · let f : ℝ → ℝ := fun t => q.eval t * weight t
    have hfun : (fun t : ℝ => Q.eval t * Real.exp (-a * t ^ 2)) = fun t => f (b * t) := by
      funext t
      rw [hQ, w]
    rw [hfun, Measure.integral_comp_mul_left f b, smul_eq_mul, abs_inv, abs_of_pos hb, haA]
    change b⁻¹ * (∫ t, f t) ≤ (2 * A) / B
    calc
      _ ≤ b⁻¹ * (A / B₀) := mul_le_mul_of_nonneg_left hqint (inv_nonneg.mpr hb.le)
      _ = A / (b * B₀) := by field_simp [hb.ne', hB₀.ne']
      _ = A / (Real.sqrt 2 * B) := by rw [hbB]
      _ ≤ A / B := by
        apply (div_le_div_iff_of_pos_left hA (by positivity) hB).mpr
        exact le_mul_of_one_le_left hB.le hs2lo
      _ ≤ _ := by
        apply (div_le_div_iff_of_pos_right hB).mpr
        linarith
  · intro r hr t
    have heval : ((⇑Polynomial.derivative)^[r] Q).eval t =
        b ^ r * ((⇑Polynomial.derivative)^[r] q).eval (b * t) := by
      simp only [Q, iterated_derivative_dilate, eval_mul, eval_C, eval_comp, eval_X]
    have hs : Real.sqrt (2 : ℝ) ^ r ≤ 2 := by
      interval_cases r
      · norm_num
      · simpa only [pow_one] using hs2hi
      · rw [hs2]
    rw [heval, abs_mul, abs_of_nonneg (pow_nonneg hb.le _), mul_assoc, w, haA]
    change b ^ r * (|((⇑Polynomial.derivative)^[r] q).eval (b * t)| * weight (b * t)) ≤ (2 * A) * B ^ r
    calc
      _ ≤ b ^ r * (A * B₀ ^ r) :=
        mul_le_mul_of_nonneg_left (hqd r hr (b * t)) (pow_nonneg hb.le _)
      _ = A * (b * B₀) ^ r := by rw [mul_pow]; ring
      _ = (A * B ^ r) * Real.sqrt 2 ^ r := by rw [hbB, mul_pow]; ring
      _ ≤ (A * B ^ r) * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

#print axioms gaussian_scaled_square_bounds

end

end LogConcaveGaussian

end

section -- NearOrigin


namespace LCMajorant

theorem one_le_eval_of_derivative_bound (q : Polynomial ℝ) {δ K : ℝ}
    (hq : q.eval 0 = 4)
    (hderiv : ∀ t : ℝ, |t| ≤ δ → |q.derivative.eval t| ≤ K)
    (hK : δ * K ≤ 3) {t : ℝ} (ht : |t| ≤ δ) : 1 ≤ q.eval t := by
  have hδ : 0 ≤ δ := (abs_nonneg t).trans ht
  have h₀ : (0 : ℝ) ∈ Set.Icc (-δ) δ := abs_le.mp (by simpa using hδ)
  have hKt : 0 ≤ K := (abs_nonneg _).trans (hderiv 0 (by simpa using hδ))
  have hmean := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => q.eval x) (f' := fun x : ℝ => q.derivative.eval x)
    (fun x _ => (q.hasDerivAt x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hderiv x (abs_le.mpr hx))
    h₀ (show t ∈ Set.Icc (-δ) δ from abs_le.mp ht)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, hq] at hmean
  have hbound : |q.eval t - 4| ≤ 3 :=
    hmean.trans ((mul_le_mul_of_nonneg_left ht hKt).trans (by rwa [mul_comm]))
  linarith [(abs_le.mp hbound).1]

private theorem exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 :=
  (Real.exp_le_exp.mpr hx).trans (by
    have h := Real.exp_bound_div_one_sub_of_interval
      (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h)

theorem laplace_weight_inv_le_two {a δ t : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hδ : δ ≤ 1 / 2) (ht : |t| ≤ δ) : (Real.exp (-a * |t|))⁻¹ ≤ 2 := by
  rw [← Real.exp_neg, neg_mul, neg_neg]
  apply exp_le_two_of_le_half
  calc
    a * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right ha₁ (abs_nonneg t)
    _ ≤ 1 / 2 := by simpa using ht.trans hδ

theorem gaussian_weight_inv_le_two {a δ t : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hδ : δ ≤ 1 / 2) (ht : |t| ≤ δ) : (Real.exp (-a * t ^ 2))⁻¹ ≤ 2 := by
  rw [← Real.exp_neg, neg_mul, neg_neg]
  apply exp_le_two_of_le_half
  have htsq : |t| ^ 2 ≤ |t| := by
    have h : |t| * |t| ≤ 1 * |t| :=
      mul_le_mul_of_nonneg_right ((ht.trans hδ).trans (by norm_num)) (abs_nonneg t)
    simpa [pow_two] using h
  calc
    a * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right ha₁ (sq_nonneg t)
    _ = |t| ^ 2 := by rw [one_mul, sq_abs]
    _ ≤ 1 / 2 := htsq.trans (ht.trans hδ)

#print axioms one_le_eval_of_derivative_bound
#print axioms laplace_weight_inv_le_two
#print axioms gaussian_weight_inv_le_two

end LCMajorant

end

section -- ScaleChoice


namespace MajorantScale

private theorem exists_even_between (x : ℝ) (hx : 0 < x) :
    ∃ N : ℕ, 2 ≤ N ∧ Even N ∧ x ≤ (N : ℝ) ∧ (N : ℝ) < x + 2 := by
  let n := ⌈x / 2⌉₊
  have hle : x / 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hlt : (n : ℝ) < x / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn : 1 ≤ n := by
    by_contra! h
    have hz : n = 0 := by omega
    simp only [hz, Nat.cast_zero] at hle
    linarith
  refine ⟨2 * n, by omega, ⟨n, by omega⟩, ?_, ?_⟩ <;>
    push_cast <;> linarith

/-- Even degrees give Laplace bandwidth within a factor of two of the desired scale. -/
theorem laplace_select (a δ c : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hcδ : 4 * δ ≤ c) :
    ∃ N : ℕ, 2 ≤ N ∧ Even N ∧
      c / (2 * δ) ≤ a * Real.log ((N : ℝ) + 2) ∧
      a * Real.log ((N : ℝ) + 2) ≤ c / δ ∧
      2 * (N : ℝ) ≤ Real.exp ((2 * c) / (a * δ)) := by
  let r := c / (a * δ)
  let e := Real.exp (r / 2)
  have had : 0 < a * δ := mul_pos ha hδ
  have had' : a * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 hδ.le
  have hr : 4 ≤ r := (le_div_iff₀ had).2 (by linarith)
  have he : 3 ≤ e := by
    dsimp only [e]
    linarith [Real.add_one_le_exp (r / 2)]
  obtain ⟨N, hN, hnEven, hlow, hhigh⟩ := exists_even_between e (by linarith)
  have heSq : e ^ 2 = Real.exp r := by
    rw [pow_two]
    dsimp only [e]
    rw [← Real.exp_add]
    congr 1
    ring
  have hinput : (N : ℝ) + 2 ≤ Real.exp r := by
    rw [← heSq]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ e + 2 by linarith)]
  have hNpos : 0 < (N : ℝ) + 2 := by positivity
  have hlogLow : r / 2 ≤ Real.log ((N : ℝ) + 2) :=
    (Real.le_log_iff_exp_le hNpos).2 (by linarith)
  have hlogHigh : Real.log ((N : ℝ) + 2) ≤ r :=
    (Real.log_le_iff_le_exp hNpos).2 hinput
  have haLow : a * (r / 2) = c / (2 * δ) := by
    dsimp only [r]
    field_simp
  have haHigh : a * r = c / δ := by
    dsimp only [r]
    field_simp
  refine ⟨N, hN, hnEven, ?_, ?_, ?_⟩
  · rw [← haLow]
    exact mul_le_mul_of_nonneg_left hlogLow ha.le
  · rw [← haHigh]
    exact mul_le_mul_of_nonneg_left hlogHigh ha.le
  · have hexp : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hr' : (2 * c) / (a * δ) = r + r := by dsimp only [r]; ring
    rw [hr', Real.exp_add]
    calc
      2 * (N : ℝ) ≤ 2 * Real.exp r := by linarith
      _ ≤ Real.exp r * Real.exp r :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)

/-- Even degrees give Gaussian bandwidth within a factor of two of the desired scale. -/
theorem gaussian_select (a δ c : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hcδ : 4 * δ ≤ c) :
    ∃ N : ℕ, 2 ≤ N ∧ Even N ∧
      c / (2 * δ) ≤ Real.sqrt (a * ((N : ℝ) + 1)) ∧
      Real.sqrt (a * ((N : ℝ) + 1)) ≤ c / δ ∧
      2 * (N : ℝ) ≤ (2 * c ^ 2) / (a * δ ^ 2) := by
  let u := c / δ
  let x := u ^ 2 / (4 * a)
  have hu : 4 ≤ u := (le_div_iff₀ hδ).2 hcδ
  have hupos : 0 < u := by linarith
  have hxpos : 0 < x := by dsimp only [x]; positivity
  have huHalf : c / (2 * δ) = u / 2 := by dsimp only [u]; ring
  have hax : a * x = u ^ 2 / 4 := by
    dsimp only [x]
    field_simp
  obtain ⟨N, hN, hnEven, hlow, hhigh⟩ := exists_even_between x hxpos
  have hlowSq : (u / 2) ^ 2 ≤ a * ((N : ℝ) + 1) := by
    calc
      (u / 2) ^ 2 = a * x := by rw [hax]; ring
      _ ≤ a * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hhighSq : a * ((N : ℝ) + 1) ≤ u ^ 2 := by
    calc
      a * ((N : ℝ) + 1) ≤ a * (x + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = u ^ 2 / 4 + 3 * a := by rw [mul_add, hax]; ring
      _ ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 4)]
  refine ⟨N, hN, hnEven, ?_, ?_, ?_⟩
  · rw [huHalf]
    exact Real.le_sqrt_of_sq_le hlowSq
  · exact Real.sqrt_le_iff.mpr ⟨hupos.le, hhighSq⟩
  · calc
      2 * (N : ℝ) ≤ 2 * u ^ 2 / a := by
        apply (le_div_iff₀ ha).2
        nlinarith
      _ = (2 * c ^ 2) / (a * δ ^ 2) := by
        dsimp only [u]
        field_simp

end MajorantScale

#print axioms MajorantScale.laplace_select
#print axioms MajorantScale.gaussian_select

end

section -- GaussianMajorant


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem lemma_4_11_gaussian :
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2) := by
  let A := gaussianSquareConstant
  have hA : 0 < A := gaussianSquareConstant_pos
  let c := min 1 (1 / (2 * A))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcA : c ≤ 1 / (2 * A) := min_le_right _ _
  let C := max A (max (2 * A / c) (2 * c ^ 2))
  have hCA : A ≤ C := le_max_left _ _
  have hCint : 2 * A / c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCdeg : 2 * c ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let δ₀ := min (1 / 2 : ℝ) (c / 4)
  refine ⟨C, hA.trans_le hCA, δ₀, lt_min (by norm_num) (by positivity), ?_⟩
  intro a ha ha1 δ hδ hδ₀
  have hδhalf : δ ≤ 1 / 2 := hδ₀.le.trans (min_le_left _ _)
  have hcδ : 4 * δ ≤ c := by
    have h := hδ₀.le.trans (min_le_right (1 / 2 : ℝ) (c / 4))
    linarith
  obtain ⟨N, hN, ⟨k, hk⟩, hlow, hhigh, hdegree⟩ :=
    MajorantScale.gaussian_select a δ c ha ha1 hδ hcδ
  have hNk : N = 2 * k := by omega
  clear hk
  subst N
  push_cast at hlow hhigh hdegree
  let B := Real.sqrt (a * (2 * (k : ℝ) + 1))
  have hB : 0 < B := by dsimp [B]; positivity
  change c / (2 * δ) ≤ B at hlow
  change B ≤ c / δ at hhigh
  obtain ⟨q, hq, hqe, hqnn, hq0, hqdeg, hqint, hqd⟩ := gaussian_scaled_square_bounds a ha k
  have hweighted (r : ℕ) (hr : r ≤ 2) (t : ℝ) :
      |((⇑Polynomial.derivative)^[r] q).eval t| ≤ A * B ^ r * (Real.exp (-a * t ^ 2))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (hqd r hr t)
  have hnear (t : ℝ) (ht : |t| ≤ δ) : |q.derivative.eval t| ≤ 2 * A * B := by
    have ht' := LCMajorant.gaussian_weight_inv_le_two ha ha1 hδhalf ht
    have h₁ := hweighted 1 (by omega) t
    simp only [Function.iterate_one, pow_one] at h₁
    calc
      _ ≤ A * B * (Real.exp (-a * t ^ 2))⁻¹ := h₁
      _ ≤ A * B * 2 := mul_le_mul_of_nonneg_left ht' (mul_nonneg hA.le hB.le)
      _ = _ := by ring
  have hsmall : δ * (2 * A * B) ≤ 3 := by
    calc
      _ ≤ δ * (2 * A * (c / δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhigh (by positivity)) hδ.le
      _ = 2 * A * c := by field_simp
      _ ≤ 1 := by
        have h := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp hcA
        linarith
      _ ≤ 3 := by norm_num
  have hs : B ≤ δ⁻¹ := by
    calc
      _ ≤ c / δ := hhigh
      _ ≤ 1 / δ := (div_le_div_iff_of_pos_right hδ).mpr hc1
      _ = _ := one_div _
  refine ⟨q, hq, hqe, hqnn, fun t ht => LCMajorant.one_le_eval_of_derivative_bound q hq0 hnear hsmall ht,
    ?_, ?_, ?_⟩
  · calc
      _ ≤ A / B := hqint
      _ ≤ A / (c / (2 * δ)) := (div_le_div_iff_of_pos_left hA hB (by positivity)).mpr hlow
      _ = (2 * A / c) * δ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCint hδ.le
  · intro r hr t
    refine (hweighted r hr t).trans ?_
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.exp_nonneg _))
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul hCA (pow_le_pow_left₀ hB.le hs _) (pow_nonneg hB.le _) (hA.le.trans hCA)
  · calc
      _ ≤ ((2 * (2 * k) : ℕ) : ℝ) := by exact_mod_cast hqdeg
      _ ≤ (2 * c ^ 2) / (a * δ ^ 2) := by push_cast; exact hdegree
      _ ≤ _ := (div_le_div_iff_of_pos_right (by positivity)).mpr hCdeg

#print axioms lemma_4_11_gaussian

end

end LogConcaveGaussian

end

theorem solution : type_of% @LogConcaveGaussian.lemma_4_11_gaussian := @LogConcaveGaussian.lemma_4_11_gaussian
