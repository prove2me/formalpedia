-- Prove2me | solution 1 for UPPIntersection.Halfspaces.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:19:16.434341+00:00
-- url     : https://prove2.me/submissions/8368ce31-3103-4210-befd-e334441d20f3

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

open MeasureTheory Set Finset
open Function (iterate_succ_apply')
open Polynomial (derivative X C)
open scoped Nat Polynomial

private noncomputable def leg (n : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

private theorem leg_coeff (n j : ℕ) :
    (leg n).coeff j = (-1 : ℝ) ^ j * (n.choose j : ℝ) * ((n+j).choose n : ℝ) := by
  simp [leg, Polynomial.coeff_shiftedLegendre]

private theorem leg_degree (n : ℕ) : (leg n).natDegree = n := by
  rw [leg, Polynomial.natDegree_map_eq_of_injective (Int.cast_injective),
    Polynomial.natDegree_shiftedLegendre]

private theorem leg_zero (n : ℕ) : (leg n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, leg_coeff]
  simp

private theorem leg_one (n : ℕ) : (leg n).eval 1 = (-1 : ℝ)^n := by
  have h := Polynomial.shiftedLegendre_eval_symm n (1 : ℝ)
  simp only [Polynomial.aeval_def, algebraMap_int_eq, ← Polynomial.eval_map] at h
  change (leg n).eval 1 = (-1 : ℝ)^n * (leg n).eval (1-1) at h
  simpa [leg_zero] using h

private theorem leg_coeff_step (n j : ℕ) :
    (leg n).coeff (j+1) * (j+1 : ℝ)^2 =
      ((j : ℝ)*(j+1) - (n : ℝ)*(n+1)) * (leg n).coeff j := by
  by_cases h : j ≤ n
  · have h₁ := Nat.choose_succ_right_eq n j
    have h₂ := Nat.choose_mul_succ_eq (n+j) n
    rw [show n+j+1-n = j+1 by omega] at h₂
    have e₁ : (n.choose (j+1) : ℝ) * (j+1) = n.choose j * ((n : ℝ)-j) := by
      exact_mod_cast (show (n.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n : ℝ)-j) by rw [← Nat.cast_sub h]; exact_mod_cast h₁)
    have e₂ : ((n+(j+1)).choose n : ℝ) * (j+1) = (n+j).choose n * (n+j+1) := by
      exact_mod_cast (by simpa [Nat.add_assoc] using h₂.symm : _)
    rw [leg_coeff, leg_coeff, pow_succ]
    calc
      _ = -((-1 : ℝ)^j) * ((n.choose (j+1) : ℝ)*(j+1)) *
          (((n+(j+1)).choose n : ℝ)*(j+1)) := by ring
      _ = _ := by rw [e₁, e₂]; ring
  · simp [leg_coeff, Nat.choose_eq_zero_of_lt (by omega : n < j),
      Nat.choose_eq_zero_of_lt (by omega : n < j+1)]

private noncomputable def weight : ℝ[X] := Polynomial.X - Polynomial.X ^ 2

private theorem weight_eval (x : ℝ) : weight.eval x = x * (1-x) := by
  simp [weight]
  ring

private theorem leg_ode (n : ℕ) :
    Polynomial.derivative (weight * (leg n).derivative) =
      -(Polynomial.C ((n : ℝ)*(n+1)) * leg n) := by
  ext j
  rw [Polynomial.coeff_derivative, weight, sub_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
  have hstep := leg_coeff_step n j
  cases j with
  | zero =>
      simp at hstep ⊢
      linarith
  | succ j =>
      rw [if_pos (by omega), show j.succ + 1 - 2 = j by omega, Polynomial.coeff_derivative]
      push_cast at hstep ⊢
      nlinarith only [hstep]

/-- The Legendre differential equation controls the maximum through the energy
`n(n+1) P² + x(1-x) (P')²`. -/
private theorem leg_abs_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(leg n).eval x| ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [leg, Polynomial.shiftedLegendre]
  let c : ℝ := n * ((n : ℝ)+1)
  have hc : 0 < c := by exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by positivity)
  let P := leg n
  let E : ℝ[X] := C c * P^2 + weight * P.derivative^2
  have hdE : E.derivative = (2 * X - 1) * P.derivative^2 := by
    have hP : weight.derivative * P.derivative + weight * P.derivative.derivative = -(C c * P) := by
      simpa only [Polynomial.derivative_mul] using leg_ode n
    have hw : weight.derivative = 1 - 2 * X := by
      simp [weight, Polynomial.derivative_sub, Polynomial.derivative_pow]
      norm_num [Polynomial.C_ofNat]
    calc
      E.derivative = 2 * P.derivative * (C c * P +
          (weight.derivative * P.derivative + weight * P.derivative.derivative)) -
          weight.derivative * P.derivative ^ 2 := by
        simp [E, Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.derivative_pow, Polynomial.C_ofNat]
        ring
      _ = _ := by rw [hP, hw]; ring
  have hE (y : ℝ) : E.eval y = c * P.eval y ^ 2 + y * (1-y) * P.derivative.eval y ^ 2 := by
    simp [E, weight_eval]
  have hE_deriv (y : ℝ) : deriv (fun z => E.eval z) y = (2*y-1)*P.derivative.eval y^2 := by
    rw [(E.hasDerivAt y).deriv, hdE]
    simp
  have hl : AntitoneOn (fun y => E.eval y) (Icc (0 : ℝ) (1/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      E.continuous.continuousOn (fun y _ => (E.hasDerivAt y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    rw [hE_deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) (sq_nonneg _)
  have hr : MonotoneOn (fun y => E.eval y) (Icc (1/2 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      E.continuous.continuousOn (fun y _ => (E.hasDerivAt y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    rw [hE_deriv]
    exact mul_nonneg (by linarith [hy.1]) (sq_nonneg _)
  have hE0 : E.eval 0 = c := by simp [hE, P, leg_zero]
  have hE1 : E.eval 1 = c := by rw [hE]; simp [P, leg_one, ← pow_mul]
  have hEx : E.eval x ≤ c := by
    rcases le_total x (1/2) with h | h
    · exact (hl (by norm_num) ⟨hx.1,h⟩ hx.1).trans_eq hE0
    · exact (hr ⟨h,hx.2⟩ (by norm_num) hx.2).trans_eq hE1
  have hs : 0 ≤ x * (1-x) * P.derivative.eval x ^ 2 :=
    mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  rw [hE] at hEx
  have hsq : P.eval x ^ 2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  exact (sq_le_one_iff_abs_le_one _).mp hsq

private theorem leg_rodrigues (n : ℕ) : C (n ! : ℝ) * leg n = derivative^[n] (weight^n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [← Polynomial.iterate_derivative_map] at h
  have hw : (X : ℝ[X]) * (1-X) = weight := by simp [weight, mul_sub, pow_two]
  simpa [leg, ← mul_pow, hw] using h

private theorem weight_iterate_endpoints (n m : ℕ) (hm : m < n) {x : ℝ}
    (hx : x = 0 ∨ x = 1) : (derivative^[m] (weight^n)).eval x = 0 := by
  obtain ⟨q, hq⟩ := Polynomial.pow_sub_dvd_iterate_derivative_pow weight n m
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, weight_eval]
  have hx' : x * (1-x) = 0 := by rcases hx with rfl | rfl <;> norm_num
  rw [hx', zero_pow (by omega), zero_mul]

private theorem parts_iterate (n m : ℕ) (hm : m ≤ n) (q : ℝ[X]) :
    (∫ x in (0 : ℝ)..1, q.eval x * (derivative^[m] (weight^n)).eval x) =
      (-1 : ℝ)^m * ∫ x in (0 : ℝ)..1, (derivative^[m] q).eval x * (weight^n).eval x := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    let v := derivative^[m] (weight^n)
    have h0 : v.eval 0 = 0 := weight_iterate_endpoints n m (by omega) (Or.inl rfl)
    have h1 : v.eval 1 = 0 := weight_iterate_endpoints n m (by omega) (Or.inr rfl)
    rw [iterate_succ_apply']
    change (∫ x in (0 : ℝ)..1, q.eval x * v.derivative.eval x) = _
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      q.continuous.continuousOn v.continuous.continuousOn
      (fun x _ => q.hasDerivAt x) (fun x _ => v.hasDerivAt x)
      (q.derivative.continuous.intervalIntegrable 0 1)
      (v.derivative.continuous.intervalIntegrable 0 1),
      h0, h1]
    simp only [mul_zero, sub_zero, zero_sub]
    rw [ih (by omega), Function.iterate_succ_apply, pow_succ]
    ring

private theorem weight_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (weight^n).eval x) = (n ! : ℝ)^2 / ((2*n+1) ! : ℝ) := by
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal]
  have hβ := Complex.betaIntegral_eq_Gamma_mul_div (u := (n : ℂ) + 1) (v := (n : ℂ) + 1)
    (by simp; positivity) (by simp; positivity)
  have hsum : (n : ℂ) + 1 + (n + 1) = ((2*n+1 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hsum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at hβ
  push_cast
  rw [sq, ← hβ]
  unfold Complex.betaIntegral
  congr 1
  funext x
  simp [weight_eval, Complex.cpow_natCast, mul_pow]

private theorem leg_iterate_top (n : ℕ) : derivative^[n] (leg n) =
    C ((n ! : ℝ) * (-1 : ℝ)^n * ((n+n).choose n : ℝ)) := by
  ext j
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
  cases j with
  | zero => simp [leg_coeff, Nat.descFactorial_self, mul_left_comm, mul_comm]
  | succ j =>
    simp only [Nat.succ_ne_zero, if_false]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [leg_degree]; omega), smul_zero]

private theorem leg_inner_aux (i j : ℕ) (hij : i ≤ j) :
    (∫ x in (0 : ℝ)..1, (leg i).eval x * (leg j).eval x) =
      if i = j then 1 / (2 * (j : ℝ) + 1) else 0 := by
  have hfac : (j ! : ℝ) ≠ 0 := by positivity
  apply (mul_right_inj' hfac).mp
  rw [← intervalIntegral.integral_const_mul]
  have hrod (x : ℝ) : (j ! : ℝ) * ((leg i).eval x * (leg j).eval x) =
      (leg i).eval x * (derivative^[j] (weight^j)).eval x := by
    rw [← leg_rodrigues, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simp_rw [hrod]
  rw [parts_iterate j j le_rfl]
  by_cases h : i = j
  · subst i
    rw [if_pos rfl, leg_iterate_top]
    simp only [Polynomial.eval_C]
    rw [intervalIntegral.integral_const_mul, weight_integral, show 2*j+1 = (j+j)+1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hchoose : ((j+j).choose j : ℝ) * (j ! : ℝ) * (j ! : ℝ) = ((j+j) ! : ℝ) := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j j
    have hp : (-1 : ℝ)^j * (-1 : ℝ)^j = 1 := by rw [← mul_pow]; simp
    rw [show (2 * (j : ℝ) + 1) = (j : ℝ) + j + 1 by ring]
    have hcancel : ((j+j).choose j : ℝ) * ((j ! : ℝ)^2) = ((j+j) ! : ℝ) := by
      simpa [pow_two, mul_assoc] using hchoose
    have hnumer : (-1 : ℝ)^j * ((j ! : ℝ) * (-1 : ℝ)^j * ((j+j).choose j : ℝ) * (j ! : ℝ)^2) =
        (j ! : ℝ) * ((j+j) ! : ℝ) := by
      calc
        _ = ((-1 : ℝ)^j * (-1 : ℝ)^j) * ((j ! : ℝ) *
            (((j+j).choose j : ℝ) * (j ! : ℝ)^2)) := by ring
        _ = _ := by rw [hp, hcancel, one_mul]
    simp only [← mul_div_assoc, hnumer, Nat.cast_add]
    field_simp
  · rw [if_neg h, Polynomial.iterate_derivative_eq_zero (by rw [leg_degree]; omega)]
    simp

private theorem leg_inner (i j : ℕ) :
    (∫ x in (0 : ℝ)..1, (leg i).eval x * (leg j).eval x) =
      if i = j then 1 / (2 * (j : ℝ) + 1) else 0 := by
  rcases le_total i j with h | h
  · exact leg_inner_aux i j h
  · simp_rw [mul_comm ((leg i).eval _)]
    rw [leg_inner_aux j i h]
    by_cases he : i = j
    · subst i; rfl
    · rw [if_neg he, if_neg (Ne.symm he)]

private noncomputable def shifted (n : ℕ) : ℝ[X] := (leg n).comp (X - 1)

private theorem shifted_eval (n : ℕ) (x : ℝ) : (shifted n).eval x = (leg n).eval (x-1) := by
  simp [shifted, Polynomial.eval_comp]

private theorem shifted_degree (n : ℕ) : (shifted n).natDegree = n := by
  rw [shifted, Polynomial.natDegree_comp, leg_degree]
  rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]

private theorem shifted_inner (i j : ℕ) :
    (∫ x in Icc (1 : ℝ) 2, (shifted i).eval x * (shifted j).eval x) =
      if i = j then 1 / (2*(j : ℝ)+1) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
    (fun x => (shifted i).eval x * (shifted j).eval x) 1
  norm_num at h
  rw [← h]
  simp [shifted_eval, leg_inner]

private theorem shifted_coeff_bound (n j : ℕ) : |(shifted n).coeff j| ≤ (10 : ℝ)^n := by
  have hsum : shifted n = ∑ r ∈ range (n+1), C ((leg n).coeff r) * (X - 1)^r := by
    unfold shifted
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (leg n), leg_degree]
    simp [Polynomial.comp, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  rw [hsum, Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ range (n+1), (2 : ℝ)^n * (4 : ℝ)^r * (n.choose r : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Polynomial.coeff_C_mul, abs_mul, leg_coeff]
      have hchoose (a b : ℕ) : (a.choose b : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast Nat.choose_le_two_pow a b
      have hb : |((X - 1 : ℝ[X])^r).coeff j| ≤ (2 : ℝ)^r := by
        rw [← Polynomial.C_1, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow]
        simpa [abs_mul, abs_pow, mul_comm] using hchoose r j
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      calc
        _ ≤ (n.choose r : ℝ) * (2 : ℝ)^(n+r) * (2 : ℝ)^r := by gcongr; exact hchoose (n+r) n
        _ = _ := by rw [pow_add, show (4 : ℝ) = 2*2 by norm_num, mul_pow]; ring
    _ = _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have h := add_pow (4 : ℝ) 1 n
      simp only [one_pow, mul_one] at h
      rw [show (∑ r ∈ range (n+1), (4 : ℝ)^r * (n.choose r : ℝ)) = (4+1 : ℝ)^n by
        simpa only [mul_comm] using h.symm, ← mul_pow]
      norm_num

private theorem shifted_expansion (d : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, q = ∑ j ∈ range (d+1), C (c j) * shifted j := by
  induction d generalizing q with
  | zero =>
    refine ⟨fun _ => q.coeff 0, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)]
    simp [shifted, leg, Polynomial.shiftedLegendre]
  | succ d ih =>
    have htop : (shifted (d+1)).coeff (d+1) ≠ 0 := by
      have hd := shifted_degree (d+1)
      have hn : shifted (d+1) ≠ 0 := by
        intro h
        rw [h, Polynomial.natDegree_zero] at hd
        omega
      simpa only [Polynomial.leadingCoeff, hd] using Polynomial.leadingCoeff_ne_zero.mpr hn
    let a := q.coeff (d+1) / (shifted (d+1)).coeff (d+1)
    let r := q - C a * shifted (d+1)
    have hr : r.natDegree ≤ d := by
      have hr₁ : r.natDegree ≤ d+1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hq ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp [shifted_degree])
      by_contra! h
      have e : r.natDegree = d+1 := by omega
      have hzero : r.coeff (d+1) = 0 := by
        simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, a]
        rw [div_mul_cancel₀ _ htop, sub_self]
      have hz : r ≠ 0 := by
        intro h; rw [h, Polynomial.natDegree_zero] at e; omega
      exact (Polynomial.leadingCoeff_ne_zero.mpr hz) (by simpa only [Polynomial.leadingCoeff, e] using hzero)
    obtain ⟨c, hc⟩ := ih r hr
    refine ⟨fun j => if j = d+1 then a else c j, ?_⟩
    rw [sum_range_succ]
    have he : (∑ j ∈ range (d+1), C (if j = d+1 then a else c j) * shifted j) = r := by
      rw [hc]
      apply sum_congr rfl
      intro j hj
      rw [if_neg (Nat.ne_of_lt (mem_range.mp hj))]
    rw [he]
    simp [r]

private noncomputable def box (k : ℕ) : Set (Fin k → ℝ) :=
  Icc (fun _ => 1) (fun _ => 2)

private noncomputable def tensor {k : ℕ} (b : Fin k → ℕ) : MvPolynomial (Fin k) ℝ :=
  ∏ i, Polynomial.aeval (MvPolynomial.X i) (shifted (b i))

private theorem tensor_eval {k : ℕ} (b : Fin k → ℕ) (x : Fin k → ℝ) :
    MvPolynomial.eval x (tensor b) = ∏ i, (shifted (b i)).eval (x i) := by
  rw [tensor, map_prod]
  apply prod_congr rfl
  intro i hi
  change MvPolynomial.aeval x (Polynomial.aeval (MvPolynomial.X i) (shifted (b i))) = _
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

private theorem box_prod_integral {k : ℕ} (f : Fin k → ℝ → ℝ) :
    (∫ x in box k, ∏ i, f i (x i)) = ∏ i, ∫ y in Icc (1 : ℝ) 2, f i y := by
  have he : box k = Set.univ.pi (fun _ => Icc (1 : ℝ) 2) := by
    ext x
    change ((∀ i, (1 : ℝ) ≤ x i) ∧ ∀ i, x i ≤ 2) ↔ _
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact forall_and.symm
  rw [he, volume_pi, Measure.restrict_pi_pi]
  apply integral_fintype_prod_eq_prod

private theorem tensor_inner {k : ℕ} (a b : Fin k → ℕ) :
    (∫ x in box k, MvPolynomial.eval x (tensor a) * MvPolynomial.eval x (tensor b)) =
        if a = b then ∏ i, 1 / (2*(b i : ℝ)+1) else 0 := by
  classical
  simp_rw [tensor_eval, ← prod_mul_distrib]
  rw [box_prod_integral (fun i y => (shifted (a i)).eval y * (shifted (b i)).eval y)]
  simp_rw [shifted_inner]
  by_cases h : a = b
  · subst a; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by simpa [funext_iff] using h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

private theorem tensor_abs_le_one {k : ℕ} (a : Fin k → ℕ) {x : Fin k → ℝ} (hx : x ∈ box k) :
    |MvPolynomial.eval x (tensor a)| ≤ 1 := by
  rw [tensor_eval, Finset.abs_prod]
  refine prod_le_one (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [shifted_eval]
  exact leg_abs_le_one _ ⟨by linarith [hx.1 i], by linarith [hx.2 i]⟩

private noncomputable abbrev exponent {k : ℕ} := (Finsupp.equivFunOnFinite : (Fin k →₀ ℕ) ≃ (Fin k → ℕ))

private theorem prod_variable_pow {k : ℕ} (b : Fin k → ℕ) :
    (∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) ℝ)^b i) =
      MvPolynomial.monomial (exponent.symm b) 1 := by
  rw [MvPolynomial.prod_X_pow]
  apply congrArg (fun a => MvPolynomial.monomial a (1 : ℝ))
  ext i
  simp [Finsupp.indicator]

private theorem tensor_coeff {k : ℕ} (a : Fin k →₀ ℕ) (b : Fin k → ℕ) :
    (tensor b).coeff a = ∏ i, (shifted (b i)).coeff (a i) := by
  classical
  have hpoly (i : Fin k) : Polynomial.aeval (MvPolynomial.X i) (shifted (b i)) =
      ∑ j ∈ range (b i+1), (MvPolynomial.C ((shifted (b i)).coeff j) : MvPolynomial (Fin k) ℝ) *
        MvPolynomial.X i ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (shifted (b i)), shifted_degree]
    simp [MvPolynomial.algebraMap_eq]
  rw [tensor]
  simp_rw [hpoly]
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  simp_rw [prod_mul_distrib, ← map_prod, prod_variable_pow, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  by_cases h : exponent a ∈ Fintype.piFinset (fun i => range (b i+1))
  · rw [sum_eq_single_of_mem (exponent a) h]
    · simp [Finsupp.equivFunOnFinite_apply]
    · intro c _ hc
      exact if_neg (fun he => hc (by simpa using congrArg exponent he))
  · have hzero : ∀ c ∈ Fintype.piFinset (fun i => range (b i+1)), exponent.symm c ≠ a := by
      intro c hc eq
      have hca : c = exponent a := by simpa using congrArg exponent eq
      exact h (hca ▸ hc)
    obtain ⟨i, hi⟩ : ∃ i, b i < a i := by
      simpa [Fintype.mem_piFinset, Finset.mem_range, Finsupp.equivFunOnFinite_apply,
        Nat.lt_succ_iff, not_forall, not_le] using h
    rw [sum_eq_zero (fun c hc => if_neg (hzero c hc)),
      prod_eq_zero (mem_univ i) (Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [shifted_degree]))]

private theorem tensor_coeff_bound {k : ℕ} (a : Fin k →₀ ℕ) (b : Fin k → ℕ) :
    |(tensor b).coeff a| ≤ (10 : ℝ) ^ (∑ i, b i) := by
  rw [tensor_coeff, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => shifted_coeff_bound (b i) (a i))

private theorem monomial_span {k D : ℕ} (a : Fin k →₀ ℕ) (r : ℝ) (ha : ∑ i, a i ≤ D) :
    MvPolynomial.monomial a r ∈
      Submodule.span ℝ (Set.range fun b : {b : Fin k → ℕ // ∑ i, b i ≤ D} => tensor b.1) := by
  classical
  have hexp (i : Fin k) := shifted_expansion (a i) (X^(a i) : ℝ[X]) (by simp)
  choose c hc using hexp
  have hx (i : Fin k) : (MvPolynomial.X i : MvPolynomial (Fin k) ℝ)^(a i) =
      ∑ j ∈ range (a i+1), MvPolynomial.C (c i j) * Polynomial.aeval (MvPolynomial.X i) (shifted j) := by
    have hh := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℝ)) (hc i)
    simpa [MvPolynomial.algebraMap_eq] using hh
  have hm : MvPolynomial.monomial a r = r • (∏ i, MvPolynomial.X i ^ (a i) : MvPolynomial (Fin k) ℝ) := by
    change _ = r • (∏ i, MvPolynomial.X i ^ (exponent a) i : MvPolynomial (Fin k) ℝ)
    rw [prod_variable_pow, Equiv.symm_apply_apply,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  apply Submodule.smul_mem
  simp_rw [hx]
  rw [Finset.prod_univ_sum]
  apply Submodule.sum_mem
  intro b hb
  simp only [Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hb
  have hbD : ∑ i, b i ≤ D := (sum_le_sum (fun i _ => hb i)).trans ha
  rw [prod_mul_distrib, ← map_prod, ← tensor]
  rw [← MvPolynomial.smul_eq_C_mul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨b, hbD⟩, rfl⟩

private theorem tensor_expansion {k D : ℕ} (p : MvPolynomial (Fin k) ℝ) (hp : p.totalDegree ≤ D) :
    ∃ c : {b : Fin k → ℕ // ∑ i, b i ≤ D} →₀ ℝ,
      p = ∑ b ∈ c.support, MvPolynomial.C (c b) * tensor b.1 := by
  classical
  have h : p ∈ Submodule.span ℝ (Set.range fun b : {b : Fin k → ℕ // ∑ i, b i ≤ D} => tensor b.1) := by
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro a ha
    apply monomial_span
    exact (le_of_eq (Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)).symm).trans
      ((MvPolynomial.le_totalDegree ha).trans hp)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  exact ⟨c, by simpa only [Finsupp.sum, MvPolynomial.smul_eq_C_mul] using hc.symm⟩

private theorem tensor_integral_coeff {k D : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (c : {b : Fin k → ℕ // ∑ i, b i ≤ D} →₀ ℝ)
    (hc : p = ∑ b ∈ c.support, MvPolynomial.C (c b) * tensor b.1)
    (b : {b : Fin k → ℕ // ∑ i, b i ≤ D}) (hb : b ∈ c.support) :
    (∫ x in box k, MvPolynomial.eval x p * MvPolynomial.eval x (tensor b.1)) =
      c b * ∏ i, 1 / (2*(b.1 i : ℝ)+1) := by
  classical
  rw [hc]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · rw [sum_eq_single_of_mem b hb]
    · rw [integral_const_mul, tensor_inner, if_pos rfl]
    · intro a _ hab
      rw [integral_const_mul, tensor_inner, if_neg (fun h => hab (Subtype.ext h)), mul_zero]
  · intro a _
    exact (continuous_const.mul ((tensor a.1).continuous_eval.mul
      (tensor b.1).continuous_eval)).continuousOn.integrableOn_compact isCompact_Icc

private theorem norm_factor (n : ℕ) : 2*(n : ℝ)+1 ≤ 3^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem tensor_coordinate_bound {k D : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (c : {b : Fin k → ℕ // ∑ i, b i ≤ D} →₀ ℝ)
    (hc : p = ∑ b ∈ c.support, MvPolynomial.C (c b) * tensor b.1)
    (b : {b : Fin k → ℕ // ∑ i, b i ≤ D}) (hb : b ∈ c.support) :
    |c b| ≤ 3^(∑ i, b.1 i) * ∫ x in box k, |MvPolynomial.eval x p| := by
  let f := fun x => MvPolynomial.eval x p * MvPolynomial.eval x (tensor b.1)
  have hf : Continuous f := p.continuous_eval.mul (tensor b.1).continuous_eval
  have hmaj : (∫ x in box k, |f x|) ≤ ∫ x in box k, |MvPolynomial.eval x p| := by
    apply integral_mono_ae
      (hf.abs.continuousOn.integrableOn_compact (isCompact_Icc (α := Fin k → ℝ)))
      (p.continuous_eval.abs.continuousOn.integrableOn_compact (isCompact_Icc (α := Fin k → ℝ)))
    have hmeas : MeasurableSet (box k) := measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas] with x hx
    change |f x| ≤ |MvPolynomial.eval x p|
    exact (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) (tensor_abs_le_one _ hx))
  have ha := (abs_integral_le_integral_abs (μ := volume.restrict (box k)) (f := f)).trans hmaj
  change |∫ x in box k, MvPolynomial.eval x p * MvPolynomial.eval x (tensor b.1)| ≤ _ at ha
  rw [tensor_integral_coeff p c hc b hb, abs_mul] at ha
  let m : ℝ := ∏ i, 1 / (2*(b.1 i : ℝ)+1)
  have hm : 0 < m := by dsimp [m]; positivity
  change |c b| * |m| ≤ _ at ha
  rw [abs_of_pos hm] at ha
  have hi : m⁻¹ ≤ (3 : ℝ)^(∑ i, b.1 i) := by
    simp only [m, one_div, ← Finset.prod_inv_distrib, inv_inv, ← Finset.prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => by positivity) (fun i _ => norm_factor (b.1 i))
  calc
    _ = m⁻¹ * (|c b| * m) := by
      rw [mul_left_comm, inv_mul_cancel₀ hm.ne', mul_one]
    _ ≤ _ := mul_le_mul hi ha (mul_nonneg (abs_nonneg _) hm.le) (by positivity)

/-- A multi-index of weight `n` injects into the words of length `n` by listing
its multiset of coordinates in the order chosen by `Multiset.toList`. -/
private theorem weight_fiber_card {k D : ℕ}
    (s : Finset {b : Fin k → ℕ // ∑ i, b i ≤ D}) (n : ℕ) :
    (s.filter (fun b => ∑ i, b.1 i = n)).card ≤ k^n := by
  classical
  let t := s.filter (fun b => ∑ i, b.1 i = n)
  let digits (b : t) := Finsupp.toMultiset (exponent.symm b.1.1)
  have hlen (b : t) : (digits b).toList.length = n := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (mem_filter.mp b.2).2
  let word (b : t) (i : Fin n) : Fin k := (digits b).toList.get (Fin.cast (hlen b).symm i)
  have hwAux (l : List (Fin k)) (m : ℕ) (h : l.length = m) :
      List.ofFn (fun i : Fin m => l.get (Fin.cast h.symm i)) = l := by
    subst m
    exact List.ofFn_get l
  have hw (b : t) : List.ofFn (word b) = (digits b).toList := hwAux _ _ (hlen b)
  have hinj : Function.Injective word := by
    intro a b hab
    have hl : (digits a).toList = (digits b).toList := by rw [← hw a, ← hw b, hab]
    have hm : digits a = digits b := by
      simpa only [Multiset.coe_toList] using
        congrArg (fun l : List (Fin k) => (l : Multiset (Fin k))) hl
    apply Subtype.ext
    apply Subtype.ext
    exact exponent.symm.injective (by simpa [digits] using congrArg Multiset.toFinsupp hm)
  simpa [t, Fintype.card_fun] using Fintype.card_le_of_injective word hinj

private theorem weight_sum_bound {k D : ℕ}
    (s : Finset {b : Fin k → ℕ // ∑ i, b i ≤ D}) (hk : 1 ≤ k) :
    (∑ b ∈ s, (30 : ℝ)^(∑ i, b.1 i)) ≤ (40 * (k : ℝ))^D := by
  classical
  have hmaps (b : {b : Fin k → ℕ // ∑ i, b i ≤ D}) (_ : b ∈ s) :
      (∑ i, b.1 i) ∈ range (D+1) := mem_range.mpr (Nat.lt_succ_of_le b.2)
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ n ∈ range (D+1), (30 * (k : ℝ))^n := by
      apply sum_le_sum
      intro n hn
      rw [sum_congr rfl (fun b hb => by rw [(mem_filter.mp hb).2]), sum_const, nsmul_eq_mul, mul_pow]
      have hcard : ((s.filter (fun b => ∑ i, b.1 i = n)).card : ℝ) ≤ (k : ℝ)^n := by
        exact_mod_cast weight_fiber_card s n
      calc
        _ ≤ (k : ℝ)^n * (30 : ℝ)^n := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := mul_comm ..
    _ ≤ (30 * (k : ℝ) + 1)^D := by
      rw [add_pow]
      apply sum_le_sum
      intro n hn
      simp only [one_pow, mul_one]
      have hchoose : (1 : ℝ) ≤ D.choose n := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hn))
      exact le_mul_of_one_le_right (by positivity) hchoose
    _ ≤ _ := by
      gcongr
      have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith

/-- Coefficients are extracted by pairing with the tensor products of the
shifted Legendre polynomials. The total-degree constraint bounds the sum of
these contributions by a one-variable binomial expansion. -/
theorem solution (k D : ℕ) (hk : 1 ≤ k) (_hD : 1 ≤ D) (p : MvPolynomial (Fin k) ℝ)
    (hp : p.totalDegree ≤ D) (α : Fin k →₀ ℕ) :
    |p.coeff α| ≤ (40 * (k : ℝ)) ^ D *
      ∫ s in Set.Icc (fun _ : Fin k => (1 : ℝ)) (fun _ => 2), |MvPolynomial.eval s p| := by
  classical
  obtain ⟨c, hc⟩ := tensor_expansion p hp
  let L := ∫ x in box k, |MvPolynomial.eval x p|
  have hL : 0 ≤ L := integral_nonneg (fun _ => abs_nonneg _)
  change |p.coeff α| ≤ _ * L
  calc
    _ = |∑ b ∈ c.support, c b * (tensor b.1).coeff α| := by
      rw [hc, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_C_mul]
    _ ≤ ∑ b ∈ c.support, |c b| * |(tensor b.1).coeff α| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun b => c b * (tensor b.1).coeff α) c.support
    _ ≤ (∑ b ∈ c.support, (30 : ℝ) ^ (∑ i, b.1 i)) * L := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro b hb
      calc
        _ ≤ ((3 : ℝ)^(∑ i, b.1 i) * L) * (10 : ℝ)^(∑ i, b.1 i) :=
          mul_le_mul (tensor_coordinate_bound p c hc b hb) (tensor_coeff_bound α b.1)
            (abs_nonneg _) (by positivity)
        _ = _ := by rw [show (30 : ℝ) = 3*10 by norm_num, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_sum_bound c.support hk) hL
