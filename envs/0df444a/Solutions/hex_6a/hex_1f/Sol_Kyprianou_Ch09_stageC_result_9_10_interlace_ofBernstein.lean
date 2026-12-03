-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_interlace_ofBernstein
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T02:12:19.832092+00:00
-- url     : https://prove2.me/submissions/2a328e0d-91c5-483e-80d2-c51a363f8404

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open scoped Nat
open Polynomial

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q)
      (hBern : ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ n →
          IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ n →
          Integrable (fun ω => ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ j)
            (P.prod ν)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ n →
          (∫ ω, ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ j ∂(P.prod ν)) =
            (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ)),
      ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t →
        0 < (Q (n - 1)).eval t := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q _ _ hn _ _ _ hQ hBern
  obtain ⟨hQ0, hLad, hCent⟩ := hQ
  obtain ⟨ρ, hρmass, hρint, hYint, hMom⟩ := hBern
  -- Notation: ã i = Q_i(0)/i!, m 0 = 1, m i = ∫_{Ici 0} t^i dρ (i ≥ 1),
  -- A k = reversed Appell polynomial Σ_{i≤k} ã i • X^(k-i).
  set ã : ℕ → ℝ := fun i => (Q i).eval 0 / (i ! : ℝ) with hãdef
  set m : ℕ → ℝ := fun i => if i = 0 then 1 else ∫ t in Set.Ici (0 : ℝ), t ^ i ∂ρ with hmdef
  set A : ℕ → Polynomial ℝ := fun k =>
    ∑ i ∈ Finset.range (k + 1), Polynomial.C (ã i) * Polynomial.X ^ (k - i) with hAdef
  have hm0 : m 0 = 1 := by simp [hmdef]
  have hm_eq : ∀ j : ℕ, 1 ≤ j → m j = ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ := by
    intro j hj
    rw [hmdef]
    dsimp only
    rw [if_neg (by omega : j ≠ 0)]
  have hã0 : ã 0 = 1 := by simp [hãdef, hQ0]
  have hm_nonneg : ∀ i : ℕ, 0 ≤ m i := by
    intro i
    by_cases hi : i = 0
    · simp [hi, hm0]
    · rw [hm_eq i (by omega)]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ici
        (fun t ht => pow_nonneg (Set.mem_Ici.mp ht) i)
  have hρfin : ρ (Set.Ici 0) < ⊤ := lt_of_le_of_lt hρmass ENNReal.one_lt_top
  have hρmassR : (ρ (Set.Ici 0)).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hρmass
    simpa using h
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
  -- Expansion of (Q k).eval and the convolution identity (ã * m) k = 0.
  have heval : ∀ k : ℕ, k ≤ n → ∀ y : ℝ,
      (Q k).eval y = ∑ i ∈ Finset.range (k + 1), (Q k).coeff i * y ^ i := by
    intro k hk y
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ.mpr (hdeg_le k hk)) y
  have hconv : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ i ∈ Finset.range (k + 1), ã (k - i) * m i = 0 := by
    intro k hk1 hkn
    have hcent := (hCent k hk1 hkn).2
    have hInt : ∀ i ∈ Finset.range (k + 1),
        Integrable (fun ω => (Q k).coeff i * ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ i) (P.prod ν) := by
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [pow_zero, mul_one]
        exact integrable_const _
      · exact (hYint i (by omega) (by omega)).const_mul _
    have hsum : (∫ ω, (Q k).eval ((Kyprianou.Ch09.B1.expMaximum X e) ω) ∂(P.prod ν)) =
        ∑ i ∈ Finset.range (k + 1), (Q k).coeff i * (∫ ω, ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ i ∂(P.prod ν)) := by
      have hterm0 : ∀ i ∈ Finset.range (k + 1),
          (Q k).coeff i * (∫ ω, ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ i ∂(P.prod ν)) =
            ∫ ω, (Q k).coeff i * ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ i ∂(P.prod ν) :=
        fun i _ => (MeasureTheory.integral_const_mul _ _).symm
      rw [Finset.sum_congr rfl hterm0, ← MeasureTheory.integral_finset_sum _ hInt]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with ω
      exact heval k hkn ((Kyprianou.Ch09.B1.expMaximum X e) ω)
    rw [hcent] at hsum
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (Q k).coeff i * (∫ ω, ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ i ∂(P.prod ν)) =
          (k ! : ℝ) * (ã (k - i) * m i) := by
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
      have hEY : (∫ ω, ((Kyprianou.Ch09.B1.expMaximum X e) ω) ^ i ∂(P.prod ν)) = (i ! : ℝ) * m i := by
        by_cases hi0 : i = 0
        · subst hi0
          simp [hm0]
        · rw [hMom i (by omega) (by omega), hm_eq i (by omega)]
      rw [hcoeff k i hi_le hkn, hEY]
      have hf1 : ((k - i) ! : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch : (k.choose i : ℝ) * (i ! : ℝ) = (k ! : ℝ) / ((k - i) ! : ℝ) := by
        have hdvd : i ! * (k - i) ! ∣ k ! :=
          Nat.factorial_mul_factorial_dvd_factorial hi_le
        have hne : ((i ! * (k - i) ! : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero i)
            (Nat.factorial_ne_zero (k - i)))
        rw [Nat.choose_eq_factorial_div_factorial hi_le, Nat.cast_div hdvd hne]
        push_cast
        rw [div_mul_eq_mul_div, mul_comm ((i ! : ℝ)) (((k - i) ! : ℝ)),
          mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
      rw [show ((k.choose i : ℝ) * (Q (k - i)).eval 0) * ((i ! : ℝ) * m i) =
          ((k.choose i : ℝ) * (i ! : ℝ)) * ((Q (k - i)).eval 0 * m i) by ring, hch]
      simp only [hãdef]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc]
    rw [Finset.sum_congr rfl hterm] at hsum
    rw [← Finset.mul_sum] at hsum
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact (mul_eq_zero.mp hsum.symm).resolve_left hkf
  -- A-polynomial basics.
  have hAeval : ∀ (k : ℕ) (t : ℝ), (A k).eval t =
      ∑ i ∈ Finset.range (k + 1), ã i * t ^ (k - i) := by
    intro k t
    simp only [hAdef]
    rw [Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X])
  have hAeq : ∀ k : ℕ, A (k + 1) =
      Polynomial.X * A k + Polynomial.C (ã (k + 1)) := by
    intro k
    have e2 : Polynomial.X * A k =
        ∑ i ∈ Finset.range (k + 1), Polynomial.C (ã i) * Polynomial.X ^ (k + 1 - i) := by
      simp only [hAdef]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
      have e : k + 1 - i = (k - i) + 1 := by omega
      rw [e, pow_succ]
      ring
    have e1 : A (k + 1) =
        ∑ i ∈ Finset.range (k + 2), Polynomial.C (ã i) * Polynomial.X ^ (k + 1 - i) := by
      simp only [hAdef]
    rw [e1, e2, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hAnext : ∀ (k : ℕ) (t : ℝ), (A (k + 1)).eval t = t * (A k).eval t + ã (k + 1) := by
    intro k t
    rw [hAeq k]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  -- Integrability of monomials / A k on Ici 0 w.r.t. ρ.
  have hmonoInt : ∀ j : ℕ, j ≤ n →
      IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero]
      haveI : IsFiniteMeasure (ρ.restrict (Set.Ici 0)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hρfin⟩
      exact integrable_const (1 : ℝ)
    · exact hρint j (by omega) hj
  have hAInt : ∀ k : ℕ, k ≤ n →
      IntegrableOn (fun t => (A k).eval t) (Set.Ici 0) ρ := by
    intro k hk
    have heq : (fun t => (A k).eval t) =
        fun t => ∑ i ∈ Finset.range (k + 1), ã i * t ^ (k - i) :=
      funext (hAeval k)
    rw [heq]
    show Integrable (fun t => ∑ i ∈ Finset.range (k + 1), ã i * t ^ (k - i))
      (ρ.restrict (Set.Ici 0))
    apply integrable_finset_sum
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
    exact (hmonoInt (k - i) (by omega)).const_mul _
  have htAInt : ∀ k : ℕ, k + 1 ≤ n →
      IntegrableOn (fun t => t * (A k).eval t) (Set.Ici 0) ρ := by
    intro k hk
    have heq : (fun t => t * (A k).eval t) =
        fun t => ∑ i ∈ Finset.range (k + 1), ã i * t ^ (k + 1 - i) := by
      funext t
      rw [hAeval k, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
      have e : k + 1 - i = (k - i) + 1 := by omega
      rw [e, pow_succ]
      ring
    rw [heq]
    show Integrable (fun t => ∑ i ∈ Finset.range (k + 1), ã i * t ^ (k + 1 - i))
      (ρ.restrict (Set.Ici 0))
    apply integrable_finset_sum
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
    exact (hmonoInt (k + 1 - i) (by omega)).const_mul _
  -- Reflected convolution.
  have hreflect : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ i ∈ Finset.range (k + 1), ã i * m (k - i) = 0 := by
    intro k hk1 hkn
    have hrefl : (∑ i ∈ Finset.range (k + 1), ã i * m (k - i)) =
        ∑ i ∈ Finset.range (k + 1), ã (k - i) * m i := by
      rw [← Finset.sum_range_reflect (fun i => ã (k - i) * m i) (k + 1)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hj)
      have e : k + 1 - 1 - j = k - j := by omega
      show ã j * m (k - j) = ã (k - (k + 1 - 1 - j)) * m (k + 1 - 1 - j)
      rw [e]
      have e2 : k - (k - j) = j := by omega
      rw [e2]
    rw [hrefl]
    exact hconv k hk1 hkn
  -- ∫ A k over Ici 0 equals ã k * (ρmass - 1) ≥ 0 once ã k ≤ 0.
  have hAint0 : ∀ k : ℕ, 1 ≤ k → k ≤ n → ã k ≤ 0 →
      0 ≤ ∫ t in Set.Ici (0 : ℝ), (A k).eval t ∂ρ := by
    intro k hk1 hkn hãk
    have hsum : (∫ t in Set.Ici (0 : ℝ), (A k).eval t ∂ρ) =
        ∑ i ∈ Finset.range (k + 1), ã i *
          (∫ t in Set.Ici (0 : ℝ), t ^ (k - i) ∂ρ) := by
      have h1 : (∫ t in Set.Ici (0 : ℝ), (A k).eval t ∂ρ) =
          ∫ t in Set.Ici (0 : ℝ),
            ∑ i ∈ Finset.range (k + 1), ã i * t ^ (k - i) ∂ρ :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ici (fun t _ => hAeval k t)
      rw [h1, MeasureTheory.integral_finset_sum _
        (fun i hi => (hmonoInt (k - i) (by
          have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
          omega)).const_mul (ã i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [MeasureTheory.integral_const_mul]
    rw [hsum, Finset.sum_range_succ]
    have hsplit : (∑ i ∈ Finset.range k, ã i *
          (∫ t in Set.Ici (0 : ℝ), t ^ (k - i) ∂ρ)) =
        ∑ i ∈ Finset.range k, ã i * m (k - i) :=
      Finset.sum_congr rfl (fun i hi => by
        rw [hm_eq (k - i) (by
          have := Finset.mem_range.mp hi; omega)])
    have hkterm : ã k * (∫ t in Set.Ici (0 : ℝ), t ^ (k - k) ∂ρ) =
        ã k * (ρ (Set.Ici 0)).toReal := by
      congr 1
      rw [Nat.sub_self]
      have hone : (∫ t in Set.Ici (0 : ℝ), t ^ 0 ∂ρ) =
          ∫ t in Set.Ici (0 : ℝ), (1 : ℝ) ∂ρ :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ici (fun t _ => pow_zero t)
      rw [hone, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [hsplit, hkterm]
    have hr := hreflect k hk1 hkn
    rw [Finset.sum_range_succ, Nat.sub_self, hm0, mul_one] at hr
    have hge : (0 : ℝ) ≤ ã k * ((ρ (Set.Ici 0)).toReal - 1) :=
      mul_nonneg_of_nonpos_of_nonpos hãk (by linarith [hρmassR])
    linarith [hr, hge]
  -- ∫ t·A k over Ici 0 equals -ã (k+1).
  have hId : ∀ k : ℕ, k + 1 ≤ n →
      (∫ t in Set.Ici (0 : ℝ), t * (A k).eval t ∂ρ) = -ã (k + 1) := by
    intro k hk
    have hsum : (∫ t in Set.Ici (0 : ℝ), t * (A k).eval t ∂ρ) =
        ∑ i ∈ Finset.range (k + 1), ã i * m (k + 1 - i) := by
      have h1 : (∫ t in Set.Ici (0 : ℝ), t * (A k).eval t ∂ρ) =
          ∫ t in Set.Ici (0 : ℝ),
            ∑ i ∈ Finset.range (k + 1), ã i * t ^ (k + 1 - i) ∂ρ :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ici (fun t ht => by
          rw [hAeval k, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
          have e : k + 1 - i = (k - i) + 1 := by omega
          rw [e, pow_succ]
          ring)
      rw [h1, MeasureTheory.integral_finset_sum _
        (fun i hi => (hmonoInt (k + 1 - i) (by
          have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
          omega)).const_mul (ã i))]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ.mp (Finset.mem_range.mp hi)
      rw [MeasureTheory.integral_const_mul, hm_eq (k + 1 - i) (by omega)]
    rw [hsum]
    have hr := hreflect (k + 1) (by omega) hk
    rw [Finset.sum_range_succ] at hr
    have hlast : ã (k + 1) * m (k + 1 - (k + 1)) = ã (k + 1) := by
      simp [hm0]
    rw [hlast] at hr
    have hsplit : (∑ i ∈ Finset.range (k + 1), ã i * m (k + 1 - i)) +
        ã (k + 1) = 0 := hr
    linarith
  -- Derivative bound: (A k)' ≥ k • A (k-1) on [0, ∞) once lower ã's are ≤ 0.
  have hAderiv_ge : ∀ k : ℕ, 1 ≤ k →
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → ã i ≤ 0) →
      ∀ t : ℝ, 0 ≤ t → (k : ℝ) * (A (k - 1)).eval t ≤ (A k).derivative.eval t := by
    intro k hk1 hsigns t ht
    have hderiv : (A k).derivative.eval t =
        ∑ i ∈ Finset.range k, ã i * ((k - i : ℕ) : ℝ) * t ^ (k - i - 1) := by
      have e1 : (A k).derivative =
          ∑ i ∈ Finset.range (k + 1),
            (Polynomial.C (ã i) * Polynomial.X ^ (k - i)).derivative := by
        simp only [hAdef]
        rw [Polynomial.derivative_sum]
      rw [e1, Polynomial.eval_finset_sum, Finset.sum_range_succ]
      have hlast : (Polynomial.C (ã k) * Polynomial.X ^ (k - k)).derivative.eval t = 0 := by
        simp
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_lt : i < k := Finset.mem_range.mp hi
      have e : (Polynomial.C (ã i) * Polynomial.X ^ (k - i)).derivative =
          Polynomial.C (ã i * ((k - i : ℕ) : ℝ)) * Polynomial.X ^ (k - i - 1) := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
          ← mul_assoc, ← Polynomial.C_mul]
      rw [e]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
    have hAm1 : (k : ℝ) * (A (k - 1)).eval t =
        ∑ i ∈ Finset.range k, (k : ℝ) * (ã i * t ^ (k - 1 - i)) := by
      have e : (k - 1) + 1 = k := by omega
      rw [hAeval (k - 1) t, e, Finset.mul_sum]
    rw [hderiv, hAm1]
    have hsum : (∑ i ∈ Finset.range k, ã i * ((k - i : ℕ) : ℝ) * t ^ (k - i - 1)) -
        (∑ i ∈ Finset.range k, (k : ℝ) * (ã i * t ^ (k - 1 - i))) =
        ∑ i ∈ Finset.range k, (-(i : ℝ)) * ã i * t ^ (k - 1 - i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ k := by
        have := Finset.mem_range.mp hi; omega
      have e2 : k - i - 1 = k - 1 - i := by omega
      have ecast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
      rw [e2, ecast]
      ring
    have hnn : 0 ≤ ∑ i ∈ Finset.range k, (-(i : ℝ)) * ã i * t ^ (k - 1 - i) := by
      apply Finset.sum_nonneg
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0]
      · have h1 : (0 : ℝ) ≤ (-(i : ℝ)) * ã i :=
          mul_nonneg_of_nonpos_of_nonpos (by simp)
            (hsigns i (by omega) (by
              have := Finset.mem_range.mp hi; omega))
        exact mul_nonneg h1 (pow_nonneg ht _)
    linarith [hsum, hnn]
  -- Layer-cake sign: ∫ t·A k dρ ≥ 0 given single-crossing and ã k ≤ 0.
  have hSign : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → (A k).eval t ≤ 0 → (A k).eval s ≤ 0) →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < (A k).eval s → 0 ≤ (A k).eval t) →
      ã k ≤ 0 →
      0 ≤ ∫ t in Set.Ici (0 : ℝ), t * (A k).eval t ∂ρ := by
    intro k hk1 hk SC1 SC2 hãk
    haveI : IsFiniteMeasure (ρ.restrict (Set.Ici 0)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hρfin⟩
    have hA0 := hAint0 k hk1 (by omega) hãk
    have hInner : ∀ c : ℝ, 0 ≤ c → 0 ≤ ∫ t in Set.Ici c, (A k).eval t ∂ρ := by
      intro c hc
      have hsplit : (∫ t in Set.Ici (0 : ℝ), (A k).eval t ∂ρ) =
          (∫ t in Set.Ico 0 c, (A k).eval t ∂ρ) +
            ∫ t in Set.Ici c, (A k).eval t ∂ρ := by
        have hdisj : Disjoint (Set.Ico 0 c) (Set.Ici c) := by
          rw [Set.disjoint_left]
          rintro x ⟨hx0, hxc⟩ hxc2
          exact (not_le.mpr hxc) (Set.mem_Ici.mp hxc2)
        have hunion : Set.Ico 0 c ∪ Set.Ici c = Set.Ici 0 :=
          Set.Ico_union_Ici_eq_Ici hc
        have h := MeasureTheory.setIntegral_union hdisj measurableSet_Ici
          ((hAInt k (by omega)).mono_set (fun x hx => Set.mem_Ici.mpr (Set.mem_Ico.mp hx).1))
          ((hAInt k (by omega)).mono_set (Set.Ici_subset_Ici.mpr hc))
        rw [hunion] at h
        exact h
      by_cases hc0 : (A k).eval c ≤ 0
      · have hnonpos : (∫ t in Set.Ico 0 c, (A k).eval t ∂ρ) ≤ 0 := by
          have h := MeasureTheory.setIntegral_nonneg measurableSet_Ico
            (μ := ρ) (f := fun t => -(A k).eval t) (fun x hx =>
              neg_nonneg.mpr (SC1 x c (Set.mem_Ico.mp hx).1
                (le_of_lt (Set.mem_Ico.mp hx).2) hc0))
          rw [MeasureTheory.integral_neg] at h
          exact neg_nonneg.mp h
        linarith [hsplit, hA0, hnonpos]
      · have hcpos : 0 < (A k).eval c := lt_of_not_ge hc0
        exact MeasureTheory.setIntegral_nonneg measurableSet_Ici
          (fun x hx => SC2 c x hc (Set.mem_Ici.mp hx) hcpos)
    -- Fubini / layer cake.
    set g : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then (A k).eval p.2 else 0 with hgdef
    have hgmeas : Measurable g := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
        measurableSet_le measurable_fst measurable_snd
      have he : g = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => (A k).eval p.2) := by
        funext p
        by_cases h1 : p.1 ≤ p.2
        · have h2 : p ∈ {p : ℝ × ℝ | p.1 ≤ p.2} := h1
          simp [hgdef, Set.indicator_apply, h2, h1]
        · have h2 : p ∉ {p : ℝ × ℝ | p.1 ≤ p.2} := h1
          simp [hgdef, Set.indicator_apply, h2, h1]
      rw [he]
      exact Measurable.indicator
        ((A k).continuous.measurable.comp measurable_snd) hset
    have hgInt : Integrable g
        ((volume.restrict (Set.Ici 0)).prod (ρ.restrict (Set.Ici 0))) := by
      refine ⟨hgmeas.aestronglyMeasurable, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
      have hcomp : (∫⁻ p, ‖g p‖ₑ ∂((volume.restrict (Set.Ici 0)).prod
            (ρ.restrict (Set.Ici 0)))) =
          ∫⁻ t in Set.Ici (0 : ℝ), ‖t * (A k).eval t‖ₑ ∂ρ := by
        have hfm : AEMeasurable (fun p => ‖g p‖ₑ)
            ((volume.restrict (Set.Ici 0)).prod (ρ.restrict (Set.Ici 0))) :=
          (measurable_enorm.comp hgmeas).aemeasurable
        rw [MeasureTheory.lintegral_prod_symm _ hfm]
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
        have ht0 : 0 ≤ t := ht
        have hind : (fun c => ‖g (c, t)‖ₑ) =
            (Set.Iic t).indicator (fun _ => ‖(A k).eval t‖ₑ) := by
          funext c
          by_cases h1 : c ≤ t
          · have h2 : c ∈ Set.Iic t := h1
            simp [hgdef, Set.indicator_apply, h2, h1]
          · have h2 : c ∉ Set.Iic t := h1
            simp [hgdef, Set.indicator_apply, h2, h1]
        rw [hind, MeasureTheory.lintegral_indicator measurableSet_Iic,
          MeasureTheory.setLIntegral_const]
        have hmeas : (volume.restrict (Set.Ici 0)) (Set.Iic t) =
            ENNReal.ofReal t := by
          rw [Measure.restrict_apply measurableSet_Iic]
          have hinter : Set.Iic t ∩ Set.Ici 0 = Set.Icc 0 t := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
            exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
          rw [hinter, Real.volume_Icc, sub_zero]
        rw [hmeas, enorm_mul, mul_comm]
        congr 1
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ht0]
      rw [hcomp]
      exact MeasureTheory.hasFiniteIntegral_iff_enorm.mp
        (htAInt k hk).hasFiniteIntegral
    have hMargT : ∀ t : ℝ, 0 ≤ t →
        (∫ c, g (c, t) ∂(volume.restrict (Set.Ici 0))) = t * (A k).eval t := by
      intro t ht0
      have hcong : (∫ c, g (c, t) ∂(volume.restrict (Set.Ici 0))) =
          ∫ c, (Set.Icc 0 t).indicator (fun _ => (A k).eval t) c
            ∂(volume.restrict (Set.Ici 0)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with c hc
        have hc0 : 0 ≤ c := hc
        by_cases h1 : c ≤ t
        · have h2 : c ∈ Set.Icc 0 t := ⟨hc0, h1⟩
          simp [hgdef, Set.indicator_apply, h2, h1]
        · have h2 : c ∉ Set.Icc 0 t := fun h => h1 h.2
          simp [hgdef, Set.indicator_apply, h2, h1]
      have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := fun x hx => hx.1
      rw [hcong, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.Measure.restrict_restrict_of_subset hsub,
        MeasureTheory.setIntegral_const, smul_eq_mul]
      congr 1
      show (volume (Set.Icc 0 t)).toReal = t
      rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht0]
    have hMargC : ∀ c : ℝ, 0 ≤ c →
        (∫ t, g (c, t) ∂(ρ.restrict (Set.Ici 0))) =
          ∫ t in Set.Ici c, (A k).eval t ∂ρ := by
      intro c hc0
      have hcong : (∫ t, g (c, t) ∂(ρ.restrict (Set.Ici 0))) =
          ∫ t, (Set.Ici c).indicator (fun t => (A k).eval t) t
            ∂(ρ.restrict (Set.Ici 0)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
        by_cases h1 : c ≤ t
        · have h2 : t ∈ Set.Ici c := h1
          simp [hgdef, Set.indicator_apply, h2, h1]
        · have h2 : t ∉ Set.Ici c := h1
          simp [hgdef, Set.indicator_apply, h2, h1]
      rw [hcong, MeasureTheory.integral_indicator measurableSet_Ici,
        MeasureTheory.Measure.restrict_restrict_of_subset
          (Set.Ici_subset_Ici.mpr hc0)]
    have hFub : (∫ t in Set.Ici (0 : ℝ), t * (A k).eval t ∂ρ) =
        ∫ c in Set.Ici (0 : ℝ), (∫ t in Set.Ici c, (A k).eval t ∂ρ) ∂volume := by
      have e1 : (∫ t in Set.Ici (0 : ℝ), t * (A k).eval t ∂ρ) =
          ∫ t, (∫ c, g (c, t) ∂(volume.restrict (Set.Ici 0)))
            ∂(ρ.restrict (Set.Ici 0)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
        exact (hMargT t (Set.mem_Ici.mp ht)).symm
      have e2 : (∫ c, (∫ t, g (c, t) ∂(ρ.restrict (Set.Ici 0)))
            ∂(volume.restrict (Set.Ici 0))) =
          ∫ c in Set.Ici (0 : ℝ), (∫ t in Set.Ici c, (A k).eval t ∂ρ) ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with c hc
        exact hMargC c (Set.mem_Ici.mp hc)
      rw [e1, ← e2]
      exact MeasureTheory.integral_integral_swap hgInt.swap
    rw [hFub]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ici
      (fun c hc => hInner c (Set.mem_Ici.mp hc))
  -- Single-crossing induction: signs of all ã j (1 ≤ j ≤ k) and SC(k).
  have hkey : ∀ k : ℕ, k ≤ n → (∀ j : ℕ, 1 ≤ j → j ≤ k → ã j ≤ 0) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → (A k).eval t ≤ 0 → (A k).eval s ≤ 0) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < (A k).eval s → 0 ≤ (A k).eval t) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j hj1 hj2 => False.elim (by omega), ?_, ?_⟩
      · intro s t hs hst ht
        have e : (A 0).eval t = 1 := by simp [hAeval, hã0]
        linarith
      · intro s t hs hst hpos
        have e : (A 0).eval t = 1 := by simp [hAeval, hã0]
        linarith
    | succ k ih =>
      intro hkn
      have ih' := ih (by omega)
      obtain ⟨hsigns_k, hSC1k, hSC2k⟩ := ih'
      by_cases hk0 : k = 0
      · subst hk0
        have hã1 : ã 1 ≤ 0 := by
          have h := hconv 1 le_rfl (by omega)
          rw [Finset.sum_range_succ, Finset.sum_range_one] at h
          simp only [Nat.sub_zero, Nat.sub_self, hm0, hã0, mul_one, one_mul] at h
          have hm1 : 0 ≤ m 1 := hm_nonneg 1
          linarith
        refine ⟨fun j hj1 hj2 => by
          have : j = 1 := by omega
          rw [this]; exact hã1, ?_, ?_⟩
        · intro s t hs hst ht
          have e1 : (A 1).eval t = t + ã 1 := by rw [hAeval, Finset.sum_range_succ, Finset.sum_range_one]; simp [hã0]
          have e2 : (A 1).eval s = s + ã 1 := by rw [hAeval, Finset.sum_range_succ, Finset.sum_range_one]; simp [hã0]
          rw [e1] at ht; rw [e2]
          linarith
        · intro s t hs hst hpos
          have e1 : (A 1).eval t = t + ã 1 := by rw [hAeval, Finset.sum_range_succ, Finset.sum_range_one]; simp [hã0]
          have e2 : (A 1).eval s = s + ã 1 := by rw [hAeval, Finset.sum_range_succ, Finset.sum_range_one]; simp [hã0]
          rw [e2] at hpos; rw [e1]
          linarith
      · have hk1 : 1 ≤ k := by omega
        have hãk : ã k ≤ 0 := hsigns_k k hk1 le_rfl
        have hãnext : ã (k + 1) ≤ 0 := by
          have hsgn := hSign k hk1 hkn hSC1k hSC2k hãk
          rw [hId k hkn] at hsgn
          linarith
        have hsigns : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 - 1 → ã i ≤ 0 :=
          fun i hi1 hi2 => hsigns_k i hi1 (by omega)
        have hderivge : ∀ t : ℝ, 0 ≤ t →
            ((k + 1 : ℕ) : ℝ) * (A k).eval t ≤ (A (k + 1)).derivative.eval t :=
          hAderiv_ge (k + 1) (by omega) hsigns
        have hMono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < (A (k + 1)).eval s →
            (A (k + 1)).eval s ≤ (A (k + 1)).eval t := by
          intro s t hs hst hpos
          have hψs : 0 < (A k).eval s := by
            by_contra hcon
            push_neg at hcon
            have e := hAnext k s
            rw [e] at hpos
            have hle : s * (A k).eval s ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hs hcon
            linarith [hãnext]
          have hψ : ∀ u ∈ Set.Icc s t, 0 ≤ (A k).eval u :=
            fun u hu => hSC2k s u hs hu.1 hψs
          have hderivnn : ∀ u ∈ interior (Set.Icc s t),
              0 ≤ deriv (fun x => (A (k + 1)).eval x) u := by
            intro u hu
            have huI : u ∈ Set.Icc s t := interior_subset hu
            have h1 := hderivge u (le_trans hs huI.1)
            have h2 : deriv (fun x => (A (k + 1)).eval x) u =
                (A (k + 1)).derivative.eval u := Polynomial.deriv _
            rw [h2]
            have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
            exact le_trans (mul_nonneg hkpos (hψ u huI)) h1
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s t)
            (A (k + 1)).continuous.continuousOn
            (A (k + 1)).differentiable.differentiableOn
            hderivnn
          exact hmono (Set.mem_Icc.mpr ⟨le_refl s, hst⟩)
            (Set.mem_Icc.mpr ⟨hst, le_refl t⟩) hst
        refine ⟨fun j hj1 hj2 => by
          by_cases hjk : j ≤ k
          · exact hsigns_k j hj1 hjk
          · have hjj : j = k + 1 := by omega
            rw [hjj]; exact hãnext, ?_, ?_⟩
        · intro s t hs hst ht
          by_contra hcon
          push_neg at hcon
          have := hMono s t hs hst hcon
          linarith
        · intro s t hs hst hpos
          exact le_trans hpos.le (hMono s t hs hst hpos)
  -- Signs at zero at every level, extracted from hkey.
  have hsign0 : ∀ j : ℕ, 1 ≤ j → j ≤ n → (Q j).eval 0 ≤ 0 := by
    intro j hj1 hjn
    have h := (hkey n le_rfl).1 j hj1 hjn
    have hfin : (Q j).eval 0 = ã j * (j ! : ℝ) := by
      simp only [hãdef]
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
    rw [hfin]
    exact mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  -- Single-crossing on [0, ∞) for the evals: negativity propagates leftwards.
  have hSC : ∀ k : ℕ, k ≤ n →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → (Q k).eval t ≤ 0 → (Q k).eval s ≤ 0 := by
    intro k
    induction k with
    | zero =>
      intro _ s t _ _ ht
      have h1 : (Q 0).eval t = 1 := by simp [hQ0]
      linarith
    | succ k ih =>
      intro hkn s t hs hst ht
      have ih' := ih (by omega)
      have hderiv : ∀ u : ℝ, deriv (fun x => (Q (k + 1)).eval x) u =
          ((k + 1 : ℕ) : ℝ) * (Q k).eval u := by
        intro u
        have h := hder (k + 1) (by omega) hkn
        rw [Nat.add_sub_cancel] at h
        have h2 : deriv (fun x => (Q (k + 1)).eval x) u =
            (Q (k + 1)).derivative.eval u := Polynomial.deriv _
        rw [h2, h]
        simp [Polynomial.eval_mul, Polynomial.eval_C]
      by_cases hks : (Q k).eval s ≤ 0
      · -- (Q k).eval ≤ 0 on [0, s]: (Q (k+1)).eval is antitone there.
        have hnn : ∀ u ∈ interior (Set.Icc 0 s),
            deriv (fun x => (Q (k + 1)).eval x) u ≤ 0 := by
          intro u hu
          have huI : u ∈ Set.Icc (0 : ℝ) s := interior_subset hu
          have hku : (Q k).eval u ≤ 0 := ih' u s huI.1 huI.2 hks
          rw [hderiv u]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hku
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
          (Q (k + 1)).continuous.continuousOn
          (Q (k + 1)).differentiable.differentiableOn hnn
        have hle : (Q (k + 1)).eval s ≤ (Q (k + 1)).eval 0 :=
          hanti (Set.mem_Icc.mpr ⟨le_refl 0, hs⟩)
            (Set.mem_Icc.mpr ⟨hs, le_refl s⟩) hs
        exact le_trans hle (hsign0 (k + 1) (by omega) hkn)
      · -- (Q k).eval ≥ 0 on [s, t]: (Q (k+1)).eval is monotone there.
        have hkpos : 0 < (Q k).eval s := lt_of_not_ge hks
        have hnn : ∀ u ∈ interior (Set.Icc s t),
            0 ≤ deriv (fun x => (Q (k + 1)).eval x) u := by
          intro u hu
          have huI : u ∈ Set.Icc s t := interior_subset hu
          have hku : 0 ≤ (Q k).eval u := by
            by_contra hcon
            push_neg at hcon
            have hle := ih' s u hs huI.1 (le_of_lt hcon)
            linarith
          rw [hderiv u]
          exact mul_nonneg (by positivity) hku
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s t)
          (Q (k + 1)).continuous.continuousOn
          (Q (k + 1)).differentiable.differentiableOn hnn
        exact le_trans (hmono (Set.mem_Icc.mpr ⟨le_refl s, hst⟩)
          (Set.mem_Icc.mpr ⟨hst, le_refl t⟩) hst) ht
  -- Conclusion: interlacing at t.
  intro t ht0 htpos
  by_contra hcon
  push_neg at hcon
  have hneg : ∀ u ∈ Set.Icc 0 t, (Q (n - 1)).eval u ≤ 0 :=
    fun u hu => hSC (n - 1) (by omega) u t hu.1 hu.2 hcon
  have hderiv : ∀ u : ℝ, deriv (fun x => (Q n).eval x) u =
      (n : ℝ) * (Q (n - 1)).eval u := by
    intro u
    have h := hder n hn le_rfl
    have h2 : deriv (fun x => (Q n).eval x) u =
        (Q n).derivative.eval u := Polynomial.deriv _
    rw [h2, h]
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have hnn : ∀ u ∈ interior (Set.Icc 0 t),
      deriv (fun x => (Q n).eval x) u ≤ 0 := by
    intro u hu
    have huI : u ∈ Set.Icc 0 t := interior_subset hu
    rw [hderiv u]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg u huI)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (Q n).continuous.continuousOn (Q n).differentiable.differentiableOn hnn
  have hle : (Q n).eval t ≤ (Q n).eval 0 :=
    hanti (Set.mem_Icc.mpr ⟨le_refl 0, ht0⟩)
      (Set.mem_Icc.mpr ⟨ht0, le_refl t⟩) ht0
  have h0 := hsign0 n hn le_rfl
  linarith
