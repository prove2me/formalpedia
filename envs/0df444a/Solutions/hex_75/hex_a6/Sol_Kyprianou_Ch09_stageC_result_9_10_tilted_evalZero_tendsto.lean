-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_tilted_evalZero_tendsto
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:11:35.109836+00:00
-- url     : https://prove2.me/submissions/0039ed75-9b7b-42ed-8354-47d482907d2d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Theorems.hex_88.hex_0a.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_integrable_moments
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open Kyprianou.Ch09
open Polynomial
open scoped Nat

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hQ : B1.AppellPolynomialFamily μ Y n Q)
    (β : ℝ → ℕ → ℝ)
    (hβ0 : ∀ θ : ℝ, 0 < θ → β θ 0 = 1)
    (hβconv : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 1 ≤ k →
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * β θ (k - i) *
          (if i = 0 then 1 else
            (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) /
              (∫ ω, Real.exp (-θ * Y ω) ∂μ))) = 0),
    ∀ k : ℕ, k ≤ n →
      Filter.Tendsto (fun m : ℕ => β (1 / ((m : ℝ) + 1)) k) Filter.atTop
        (nhds ((Q k).eval 0)) := by
  intro Ω _ μ _ Y n Q hY0 hQ β hβ0 hβconv
  -- L6: all moments up to n are integrable.
  have hL6 : ∀ j : ℕ, j ≤ n → Integrable (fun ω => (Y ω) ^ j) μ :=
    fun j hj => Kyprianou.Ch09.stageC_result_9_10_appell_integrable_moments
      μ Y n Q hQ j hj
  obtain ⟨hQ0, hLad, hCent⟩ := hQ
  have hθpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  by_cases hn0 : n = 0
  · -- Degenerate case: only k = 0, both sides are 1.
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have e1 : (Q 0).eval 0 = 1 := by rw [hQ0]; simp
    rw [e1]
    have e2 : (fun m : ℕ => β (1 / ((m : ℝ) + 1)) 0) = fun _ => (1 : ℝ) :=
      funext fun m => hβ0 _ (hθpos m)
    rw [e2]
    exact tendsto_const_nhds
  · -- Main case n ≥ 1.
    have hn1 : 1 ≤ n := by omega
    have hYsm : AEStronglyMeasurable Y μ := by
      have h := (hL6 1 hn1).aestronglyMeasurable
      simpa only [pow_one] using h
    have hθlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    -- Measurability helpers.
    have hsm_pow : ∀ i : ℕ, AEStronglyMeasurable (fun ω => (Y ω) ^ i) μ :=
      fun i => AEStronglyMeasurable.pow hYsm i
    have hsm_exp : ∀ θ : ℝ, AEStronglyMeasurable (fun ω => Real.exp (-θ * Y ω)) μ :=
      fun θ => AEStronglyMeasurable.congr
        (Real.continuous_exp.comp_aestronglyMeasurable
          (AEStronglyMeasurable.const_mul hYsm (-θ)))
        (Filter.Eventually.of_forall fun _ => rfl)
    have hsm_F : ∀ (i : ℕ) (m : ℕ),
        AEStronglyMeasurable
          (fun ω => (Y ω) ^ i * Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω)) μ :=
      fun i m => (hsm_pow i).mul (hsm_exp _)
    -- Pointwise limit of the exponential factor, a.e.
    have hexp_lim : ∀ᵐ ω ∂μ, Tendsto
        (fun m : ℕ => Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω)) atTop (nhds 1) := by
      filter_upwards [hY0] with ω hω
      have harg : Tendsto (fun m : ℕ => -(1 / ((m : ℝ) + 1)) * Y ω) atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) * Y ω) atTop
            (nhds (0 * Y ω)) := hθlim.mul_const (Y ω)
        rw [zero_mul] at h1
        have h2 := h1.neg
        rw [neg_zero] at h2
        exact Tendsto.congr (fun m => (neg_mul _ _).symm) h2
      have h := (Real.continuous_exp.tendsto 0).comp harg
      simpa only [Function.comp_def, Real.exp_zero] using h
    have hexp_le : ∀ (m : ℕ), ∀ᵐ ω ∂μ,
        Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ≤ 1 := by
      intro m
      filter_upwards [hY0] with ω hω
      have h0 : -(1 / ((m : ℝ) + 1)) * Y ω ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg (hθpos m).le hω)
      have hle := Real.exp_le_exp.mpr h0
      simpa using hle
    -- (a) Tilted numerator moments converge: DCT with dominator (Y ω)^i.
    have hw : ∀ i : ℕ, i ≤ n → Tendsto
        (fun m : ℕ => ∫ ω, (Y ω) ^ i * Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ)
        atTop (nhds (∫ ω, (Y ω) ^ i ∂μ)) := by
      intro i hi
      refine tendsto_integral_of_dominated_convergence (fun ω => (Y ω) ^ i)
        (fun m => hsm_F i m) (hL6 i hi) ?_ ?_
      · intro m
        filter_upwards [hY0, hexp_le m] with ω hω hle
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg hω i) (Real.exp_nonneg _))]
        exact mul_le_of_le_one_right (pow_nonneg hω i) hle
      · filter_upwards [hY0, hexp_lim] with ω hω hlim
        have h : Tendsto (fun m : ℕ => (Y ω) ^ i *
            Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω)) atTop (nhds ((Y ω) ^ i * 1)) :=
          tendsto_const_nhds.mul hlim
        simpa using h
    -- (a') φ(θ_m) → 1: DCT with dominator 1.
    have hφ : Tendsto (fun m : ℕ => ∫ ω, Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ)
        atTop (nhds 1) := by
      have h : Tendsto (fun m : ℕ => ∫ ω, Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ)
          atTop (nhds (∫ ω, (1 : ℝ) ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun m => hsm_exp (1 / ((m : ℝ) + 1))) (integrable_const 1) ?_ ?_
      · simpa using h
      · intro m
        filter_upwards [hexp_le m] with ω hle
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact hle
      · filter_upwards [hexp_lim] with ω hlim
        exact hlim
    -- (a'') Tilted moments converge to untilted moments.
    have hvt : ∀ i : ℕ, i ≤ n → Tendsto
        (fun m : ℕ => (∫ ω, (Y ω) ^ i * Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ) /
          (∫ ω, Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ))
        atTop (nhds (∫ ω, (Y ω) ^ i ∂μ)) := by
      intro i hi
      have h := (hw i hi).div hφ (by norm_num : (1 : ℝ) ≠ 0)
      rw [div_one] at h
      exact Tendsto.congr (fun m => rfl) h
    -- Polynomial algebra from the evalZero proof: degree bound, iterated ladder,
    -- Taylor coefficients.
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
    have heval : ∀ k : ℕ, k ≤ n → ∀ y : ℝ,
        (Q k).eval y = ∑ i ∈ Finset.range (k + 1), (Q k).coeff i * y ^ i := by
      intro k hk y
      exact Polynomial.eval_eq_sum_range' (Nat.lt_succ.mpr (hdeg_le k hk)) y
    -- (b) The untilted constants obey the same convolution, with v 0 = 1.
    have hv0 : (∫ ω, (Y ω) ^ 0 ∂μ) = 1 := by simp
    have hconv0 : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (Q (k - i)).eval 0 *
          (∫ ω, (Y ω) ^ i ∂μ) = 0 := by
      intro k hk1 hkn
      have hcent := (hCent k hk1 hkn).2
      have hInt : ∀ i ∈ Finset.range (k + 1),
          Integrable (fun ω => (Q k).coeff i * (Y ω) ^ i) μ := by
        intro i hi
        have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
        exact (hL6 i (by omega)).const_mul _
      have hsum : (∫ ω, (Q k).eval (Y ω) ∂μ) =
          ∑ i ∈ Finset.range (k + 1), (Q k).coeff i * (∫ ω, (Y ω) ^ i ∂μ) := by
        have hterm0 : ∀ i ∈ Finset.range (k + 1),
            (Q k).coeff i * (∫ ω, (Y ω) ^ i ∂μ) =
              ∫ ω, (Q k).coeff i * (Y ω) ^ i ∂μ :=
          fun i _ => (MeasureTheory.integral_const_mul _ _).symm
        rw [Finset.sum_congr rfl hterm0, ← MeasureTheory.integral_finset_sum _ hInt]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ω
        exact heval k hkn (Y ω)
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (Q k).coeff i * (∫ ω, (Y ω) ^ i ∂μ) =
            (Nat.choose k i : ℝ) * (Q (k - i)).eval 0 * (∫ ω, (Y ω) ^ i ∂μ) := by
        intro i hi
        have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
        rw [hcoeff k i hi_le hkn]
      rw [Finset.sum_congr rfl hterm] at hsum
      rw [hcent] at hsum
      exact hsum.symm
    -- Isolation of the i = 0 term of a vanishing convolution over range (k+1).
    have isolate : ∀ (k : ℕ) (a : ℕ → ℝ),
        (∑ i ∈ Finset.range (k + 1), a i) = 0 →
        a 0 = -∑ i ∈ Finset.range k, a (i + 1) := by
      intro k a ha
      rw [Finset.sum_range_succ'] at ha
      linarith
    -- (c) Strong induction on k.
    have hmain : ∀ k : ℕ, k ≤ n → Tendsto
        (fun m : ℕ => β (1 / ((m : ℝ) + 1)) k) atTop (nhds ((Q k).eval 0)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k IH =>
        intro hkn
        by_cases hk0 : k = 0
        · subst hk0
          have e1 : (Q 0).eval 0 = 1 := by rw [hQ0]; simp
          rw [e1]
          have e2 : (fun m : ℕ => β (1 / ((m : ℝ) + 1)) 0) = fun _ => (1 : ℝ) :=
            funext fun m => hβ0 _ (hθpos m)
          rw [e2]
          exact tendsto_const_nhds
        · have hk1 : 1 ≤ k := by omega
          -- Tilted recursion, i = 0 term isolated.
          have hβeq : ∀ m : ℕ, β (1 / ((m : ℝ) + 1)) k =
              -∑ i ∈ Finset.range k, (Nat.choose k (i + 1) : ℝ) *
                β (1 / ((m : ℝ) + 1)) (k - (i + 1)) *
                ((∫ ω, (Y ω) ^ (i + 1) *
                    Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ) /
                  (∫ ω, Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ)) := by
            intro m
            have h := isolate k
              (fun i => (Nat.choose k i : ℝ) * β (1 / ((m : ℝ) + 1)) (k - i) *
                (if i = 0 then 1 else
                  (∫ ω, (Y ω) ^ i * Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ) /
                    (∫ ω, Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ)))
              (hβconv _ (hθpos m) k hk1)
            have ha0 : (Nat.choose k 0 : ℝ) * β (1 / ((m : ℝ) + 1)) (k - 0) *
                (if (0 : ℕ) = 0 then (1 : ℝ) else
                  (∫ ω, (Y ω) ^ 0 * Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ) /
                    (∫ ω, Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ)) =
                β (1 / ((m : ℝ) + 1)) k := by simp
            rw [ha0] at h
            exact h
          -- Untilted recursion, i = 0 term isolated.
          have hQeq : (Q k).eval 0 =
              -∑ i ∈ Finset.range k, (Nat.choose k (i + 1) : ℝ) *
                (Q (k - (i + 1))).eval 0 * (∫ ω, (Y ω) ^ (i + 1) ∂μ) := by
            have h := isolate k
              (fun i => (Nat.choose k i : ℝ) * (Q (k - i)).eval 0 *
                (∫ ω, (Y ω) ^ i ∂μ))
              (hconv0 k hk1 hkn)
            have ha0 : (Nat.choose k 0 : ℝ) * (Q (k - 0)).eval 0 *
                (∫ ω, (Y ω) ^ 0 ∂μ) = (Q k).eval 0 := by
              rw [hv0]; simp
            rw [ha0] at h
            exact h
          -- Continuity of the recursion.
          have hlim_sum : Tendsto
              (fun m : ℕ => ∑ i ∈ Finset.range k, (Nat.choose k (i + 1) : ℝ) *
                β (1 / ((m : ℝ) + 1)) (k - (i + 1)) *
                ((∫ ω, (Y ω) ^ (i + 1) *
                    Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ) /
                  (∫ ω, Real.exp (-(1 / ((m : ℝ) + 1)) * Y ω) ∂μ)))
              atTop (nhds (∑ i ∈ Finset.range k, (Nat.choose k (i + 1) : ℝ) *
                (Q (k - (i + 1))).eval 0 * (∫ ω, (Y ω) ^ (i + 1) ∂μ))) := by
            apply tendsto_finset_sum
            intro i hi
            have hi_lt : i < k := Finset.mem_range.mp hi
            exact (tendsto_const_nhds.mul
              (IH (k - (i + 1)) (by omega) (by omega))).mul
              (hvt (i + 1) (by omega))
          have hT := hlim_sum.neg
          rw [← hQeq] at hT
          exact Tendsto.congr (fun m => (hβeq m).symm) hT
    intro k hk
    exact hmain k hk
