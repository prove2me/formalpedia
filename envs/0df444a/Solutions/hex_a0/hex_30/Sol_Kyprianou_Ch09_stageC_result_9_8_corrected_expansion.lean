-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_8_corrected_expansion
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T22:32:11.257941+00:00
-- url     : https://prove2.me/submissions/d91e8eee-6d97-4bff-9867-b3f4ff4c27c2

import Mathlib
import Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open Polynomial Finset
open scoped Nat

universe u

theorem solution :
    ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → ℝ → ℝ)
      (hQ : Kyprianou.Ch09.C1.IsAppellUpToPolynomial P Y n Q)
      (x y : ℝ),
      Q n (x + y) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Q k y * x ^ (n - k) := by
  intro Ω _ P _ Y n Q hQ x y
  obtain ⟨hQ0, hQpoly, hQderiv, -⟩ := hQ
  -- Coefficient forms for each `Q m`, `1 ≤ m ≤ n`, from the polynomial-form clause.
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ a : ℕ → ℝ, ∀ t : ℝ, Q m t = ∑ i ∈ Finset.range (m + 1), a i * t ^ i := by
    intro m hm1 hmn
    obtain ⟨a, ha⟩ := hQpoly (m - 1) (by omega)
    refine ⟨a, fun t => ?_⟩
    have h := ha t
    rw [Nat.sub_add_cancel hm1] at h
    have e2 : m - 1 + 2 = m + 1 := by omega
    rw [e2] at h
    exact h
  have aex : ∃ a : ℕ → ℕ → ℝ, ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∀ t : ℝ, Q m t = ∑ i ∈ Finset.range (m + 1), a m i * t ^ i := by
    choose a ha using key
    refine ⟨fun m i => if h : 1 ≤ m ∧ m ≤ n then a m h.1 h.2 i else 0, ?_⟩
    intro m hm1 hmn t
    show Q m t = ∑ i ∈ Finset.range (m + 1),
      (if h : 1 ≤ m ∧ m ≤ n then a m h.1 h.2 i else 0) * t ^ i
    rw [ha m hm1 hmn t]
    apply Finset.sum_congr rfl
    intro i _
    rw [dif_pos ⟨hm1, hmn⟩]
  obtain ⟨a, ha⟩ := aex
  -- The polynomials `p m` realising `Q m`.
  set p : ℕ → Polynomial ℝ := fun m =>
    if m = 0 then 1 else ∑ i ∈ Finset.range (m + 1), Polynomial.C (a m i) * Polynomial.X ^ i with hp
  have eval_p : ∀ m : ℕ, m ≤ n → ∀ t : ℝ, (p m).eval t = Q m t := by
    intro m hm t
    by_cases hm0 : m = 0
    · subst hm0
      rw [hp]
      simp [hQ0 t]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hpm : p m = ∑ i ∈ Finset.range (m + 1), Polynomial.C (a m i) * Polynomial.X ^ i := by
        rw [hp]
        simp [hm0]
      rw [hpm, Polynomial.eval_finsetSum]
      have hsum : (∑ i ∈ Finset.range (m + 1), (Polynomial.C (a m i) * Polynomial.X ^ i).eval t)
          = ∑ i ∈ Finset.range (m + 1), a m i * t ^ i :=
        Finset.sum_congr rfl fun i _ => by simp
      rw [hsum]
      exact (ha m hm1 hm t).symm
  -- The ladder, at polynomial level.
  have ladder : ∀ k : ℕ, k < n →
      (p (k + 1)).derivative = ((k + 1 : ℕ) : ℝ) • p k := by
    intro k hk
    apply Polynomial.funext
    intro t
    have hfun : (fun s => (p (k + 1)).eval s) = Q (k + 1) :=
      funext fun s => eval_p (k + 1) (by omega) s
    have h1 : (p (k + 1)).derivative.eval t = deriv (Q (k + 1)) t := by
      rw [← Polynomial.deriv, hfun]
    rw [h1, hQderiv k hk t, smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      eval_p k (by omega) t]
    simp only [Nat.cast_add, Nat.cast_one]
  -- Iterated derivatives of `p n`.
  have iter : ∀ i : ℕ, i ≤ n →
      Polynomial.derivative^[i] (p n) = ((n ! : ℝ) / (n - i) !) • p (n - i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [Nat.factorial_ne_zero]
    | succ i ih =>
      intro hi
      have hi' : i ≤ n := by omega
      set j := n - (i + 1) with hj
      have hstep : Polynomial.derivative^[i + 1] (p n)
          = Polynomial.derivative (Polynomial.derivative^[i] (p n)) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep, ih hi', Polynomial.derivative_smul]
      have e : n - i = j + 1 := by omega
      have hderiv : Polynomial.derivative (p (n - i)) = ((j + 1 : ℕ) : ℝ) • p j := by
        have hpp : p (n - i) = p (j + 1) := by rw [e]
        rw [hpp, ladder j (by omega : j < n)]
      rw [hderiv, smul_smul]
      have hscalar : ((n ! : ℝ) / (n - i) !) * ((j + 1 : ℕ) : ℝ) = (n ! : ℝ) / (j !) := by
        have hfact : ((j + 1) ! : ℝ) = (j + 1) * (j ! : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hj0 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hji : ((j : ℝ) + 1) ≠ 0 := by positivity
        have escalar : (n ! : ℝ) / (n - i) ! = (n ! : ℝ) / (j + 1) ! := by
          rw [e]
        rw [escalar, hfact]
        simp only [Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hscalar]
  -- Taylor coefficients of `p n` at `y`.
  have coeff_eq : ∀ i : ℕ, i ≤ n →
      (Polynomial.taylor y (p n)).coeff i = (n.choose i : ℝ) * Q (n - i) y := by
    intro i hi
    have hfact : (i ! : ℝ) * (Polynomial.taylor y (p n)).coeff i
        = ((n ! : ℝ) / (n - i) !) * Q (n - i) y := by
      have h1 : ((i ! • Polynomial.hasseDeriv i) (p n))
          = Polynomial.derivative^[i] (p n) := by
        have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := i)) (p n)
        exact h
      calc (i ! : ℝ) * (Polynomial.taylor y (p n)).coeff i
          = (i ! : ℝ) * (Polynomial.hasseDeriv i (p n)).eval y := by
            rw [Polynomial.taylor_coeff]
        _ = ((i ! : ℕ) • (Polynomial.hasseDeriv i (p n))).eval y := by
            simp [nsmul_eq_mul]
        _ = (Polynomial.derivative^[i] (p n)).eval y := by
            rw [← h1]
            simp only [LinearMap.smul_apply]
        _ = (((n ! : ℝ) / (n - i) !) • p (n - i)).eval y := by
            rw [iter i hi]
        _ = ((n ! : ℝ) / (n - i) !) * (p (n - i)).eval y := by
            rw [smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
        _ = ((n ! : ℝ) / (n - i) !) * Q (n - i) y := by
            rw [eval_p (n - i) (by omega) y]
    have hi0 : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hchoose : (n.choose i : ℝ) = (n ! : ℝ) / (n - i) ! / i ! := by
      have hdvd : i ! * (n - i) ! ∣ n ! := Nat.factorial_mul_factorial_dvd_factorial hi
      have hne : ((i ! * (n - i) ! : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero (n - i)))
      rw [Nat.choose_eq_factorial_div_factorial hi, Nat.cast_div hdvd hne]
      push_cast
      rw [div_div, mul_comm]
    have hS : (n.choose i : ℝ) * (i ! : ℝ) = (n ! : ℝ) / (n - i) ! := by
      rw [hchoose, div_mul_cancel₀ _ hi0]
    apply mul_left_cancel₀ hi0
    rw [← mul_assoc, mul_comm (i ! : ℝ) (n.choose i : ℝ), hS]
    exact hfact
  -- Degree bound and final assembly.
  have hdeg : (p n).natDegree ≤ n := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [hp]
      simp
    · have hpn : p n = ∑ i ∈ Finset.range (n + 1), Polynomial.C (a n i) * Polynomial.X ^ i := by
        rw [hp]
        simp [hn0]
      rw [hpn]
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      apply Finset.sup_le
      intro i hi
      simp only [Function.comp_apply]
      refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
      exact Nat.lt_succ.mp (Finset.mem_range.mp hi)
  calc Q n (x + y) = (p n).eval (x + y) := (eval_p n le_rfl (x + y)).symm
    _ = (Polynomial.taylor y (p n)).eval x :=
        (Polynomial.taylor_eval y (p n) x).symm
    _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.taylor y (p n)).coeff i * x ^ i :=
        Polynomial.eval_eq_sum_range' (p := Polynomial.taylor y (p n)) (n := n + 1)
          (by rw [Polynomial.natDegree_taylor]; exact Nat.lt_succ.mpr hdeg) x
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Q (n - i) y * x ^ i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [coeff_eq i (by have := Finset.mem_range.mp hi; omega)]
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Q k y * x ^ (n - k) := by
        rw [← Finset.sum_range_reflect (fun i => (n.choose i : ℝ) * Q (n - i) y * x ^ i) (n + 1)]
        apply Finset.sum_congr rfl
        intro k hk
        have hk_le : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have e1 : n + 1 - 1 - k = n - k := by omega
        rw [e1, Nat.sub_sub_self hk_le, Nat.choose_symm hk_le]
