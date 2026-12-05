-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_appell_integrable_moments
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T08:20:28.334844+00:00
-- url     : https://prove2.me/submissions/17b5f36b-0a92-40b4-ae32-5716e44b3a28

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open scoped Nat

theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : Ω → ℝ)
      (n : ℕ) (Q : ℕ → Polynomial ℝ)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily μ Y n Q),
      ∀ j : ℕ, j ≤ n → Integrable (fun ω => (Y ω) ^ j) μ := by
  intro Ω _ μ _ Y n Q hQ
  obtain ⟨hQ0, hLad, hCent⟩ := hQ
  -- natDegree bound from the ladder, by coefficient vanishing.
  have hdeg_le : ∀ k : ℕ, k ≤ n → (Q k).natDegree ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp [hQ0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_cases hj0 : j = 0
      · simp [hj0] at hj
      · have hder : (Q (k + 1)).derivative = Polynomial.C (k + 1 : ℝ) * Q k :=
          hLad k (by omega)
        have hck : (Q k).coeff (j - 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          omega
        have key : (j : ℝ) * (Q (k + 1)).coeff j = 0 := by
          have h := Polynomial.coeff_derivative (p := Q (k + 1)) (n := j - 1)
          rw [hder, Polynomial.coeff_C_mul, hck, mul_zero] at h
          have hc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          rw [show (j - 1) + 1 = j by omega, hc, sub_add_cancel] at h
          rw [mul_comm] at h
          exact h.symm
        have hjpos : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
        rcases mul_eq_zero.mp key with h | h
        · exact absurd h hjpos
        · exact h
  -- Iterated ladder.
  have hderC : ∀ (i : ℕ) (c : ℝ) (p : Polynomial ℝ),
      Polynomial.derivative^[i] (Polynomial.C c * p) =
        Polynomial.C c * Polynomial.derivative^[i] p := by
    intro i
    induction i with
    | zero => intro c p; simp
    | succ i ih =>
      intro c p
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
        Function.iterate_succ_apply']
  have hder : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Q k).derivative = Polynomial.C (k : ℝ) * Q (k - 1) := by
    intro k hk1 hkn
    have h := hLad (k - 1) (by omega)
    have e : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
    rw [Nat.sub_add_cancel hk1, e] at h
    exact h
  have hiter : ∀ i k : ℕ, i ≤ k → k ≤ n →
      Polynomial.derivative^[i] (Q k) =
        Polynomial.C ((k ! : ℝ) / ((k - i) ! : ℝ)) * Q (k - i) := by
    intro i
    induction i with
    | zero =>
      intro k _ _
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
        Polynomial.C_1, one_mul]
    | succ i ih =>
      intro k hik hkn
      rw [Function.iterate_succ_apply', ih k (by omega) hkn,
        Polynomial.derivative_C_mul, hder (k - i) (by omega) (by omega),
        ← mul_assoc, ← Polynomial.C_mul]
      have e1 : k - i - 1 = k - (i + 1) := by omega
      rw [e1]
      congr 1
      have hf2 : ((k - (i + 1)) ! : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfact : ((k - i) ! : ℝ) = (k - i : ℝ) * ((k - (i + 1)) ! : ℝ) := by
        have e : k - i - 1 + 1 = k - i := by omega
        conv_lhs => rw [← e]
        rw [Nat.factorial_succ]
        push_cast
        have ecast : ((k - i - 1 : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) - 1 := by
          rw [show k - i - 1 = k - (i + 1) by omega,
            Nat.cast_sub (by omega : i + 1 ≤ k)]
          push_cast
          ring
        rw [show k - (i + 1) = k - i - 1 by omega, ecast]
        ring
      have hcast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) :=
        Nat.cast_sub (by omega : i ≤ k)
      have hne2 : (k : ℝ) - (i : ℝ) ≠ 0 := by
        rw [← hcast]
        exact Nat.cast_ne_zero.mpr (by omega)
      rw [hfact, hcast, div_mul_eq_mul_div,
        mul_comm ((k ! : ℝ)) ((k : ℝ) - (i : ℝ)), mul_div_mul_left _ _ hne2]
  -- Taylor coefficient of Q k at 0.
  have hcoeff : ∀ k i : ℕ, i ≤ k → k ≤ n →
      (Q k).coeff i = (k.choose i : ℝ) * (Q (k - i)).eval 0 := by
    intro k i hi hkn
    have hfact : (i ! : ℝ) * (Q k).coeff i =
        ((k ! : ℝ) / (k - i) !) * (Q (k - i)).eval 0 := by
      have h1 : ((i ! • Polynomial.hasseDeriv i) (Q k))
          = Polynomial.derivative^[i] (Q k) :=
        congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := i)) (Q k)
      have htay : (Q k).coeff i = (Polynomial.hasseDeriv i (Q k)).eval 0 := by
        have h : (Polynomial.taylor 0 (Q k)).coeff i =
            (Polynomial.hasseDeriv i (Q k)).eval 0 :=
          Polynomial.taylor_coeff (r := (0 : ℝ)) (f := Q k) (n := i)
        rwa [Polynomial.taylor_zero] at h
      calc (i ! : ℝ) * (Q k).coeff i
          = (i ! : ℝ) * (Polynomial.hasseDeriv i (Q k)).eval 0 := by
            rw [htay]
        _ = ((i ! : ℕ) • (Polynomial.hasseDeriv i (Q k))).eval 0 := by
            simp [nsmul_eq_mul]
        _ = (Polynomial.derivative^[i] (Q k)).eval 0 := by
            rw [← h1]
            simp only [LinearMap.smul_apply]
        _ = ((k ! : ℝ) / (k - i) !) * (Q (k - i)).eval 0 := by
            rw [hiter i k hi hkn, Polynomial.eval_mul, Polynomial.eval_C]
    have hi0 : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hchoose : (k.choose i : ℝ) = (k ! : ℝ) / (k - i) ! / i ! := by
      have hdvd : i ! * (k - i) ! ∣ k ! := Nat.factorial_mul_factorial_dvd_factorial hi
      have hne : ((i ! * (k - i) ! : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero i)
          (Nat.factorial_ne_zero (k - i)))
      rw [Nat.choose_eq_factorial_div_factorial hi, Nat.cast_div hdvd hne]
      push_cast
      rw [div_div, mul_comm]
    have hS : (k.choose i : ℝ) * (i ! : ℝ) = (k ! : ℝ) / (k - i) ! := by
      rw [hchoose, div_mul_cancel₀ _ hi0]
    apply mul_left_cancel₀ hi0
    rw [← mul_assoc, mul_comm (i ! : ℝ) (k.choose i : ℝ), hS]
    exact hfact
  -- Expansion of (Q k).eval.
  have heval : ∀ k : ℕ, k ≤ n → ∀ y : ℝ,
      (Q k).eval y = ∑ i ∈ Finset.range (k + 1), (Q k).coeff i * y ^ i := by
    intro k hk y
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ.mpr (hdeg_le k hk)) y
  -- Main induction on j (strong: the step uses every lower power).
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero]
      exact integrable_const 1
    · have hj1 : 1 ≤ j := by omega
      -- Q j is monic: its top coefficient is 1.
      have htop : (Q j).coeff j = 1 := by
        rw [hcoeff j j le_rfl hj, Nat.sub_self]
        simp [hQ0]
      -- Integrability of Q j ∘ Y from the centring clause.
      have hQj : Integrable (fun ω => (Q j).eval (Y ω)) μ :=
        (hCent j hj1 hj).1
      -- Integrability of the lower-power sum, term by term via IH.
      have hSum : Integrable
          (fun ω => ∑ i ∈ Finset.range j, (Q j).coeff i * (Y ω) ^ i) μ := by
        apply integrable_finset_sum
        intro i hi
        have hi_lt : i < j := Finset.mem_range.mp hi
        exact (ih i hi_lt (by omega)).const_mul _
      -- Pointwise: (Y ω)^j = (Q j).eval (Y ω) − lower sum.
      have hEq : (fun ω => (Y ω) ^ j) =
          fun ω => (Q j).eval (Y ω) -
            ∑ i ∈ Finset.range j, (Q j).coeff i * (Y ω) ^ i := by
        funext ω
        have h := heval j hj (Y ω)
        rw [Finset.sum_range_succ, htop, one_mul] at h
        rw [h]
        ring
      rw [hEq]
      exact hQj.sub hSum
