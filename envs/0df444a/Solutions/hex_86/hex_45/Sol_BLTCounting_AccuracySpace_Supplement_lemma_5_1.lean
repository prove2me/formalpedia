-- Prove2me | solution 1 for BLTCounting.AccuracySpace.Supplement.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:06:25.325802+00:00
-- url     : https://prove2.me/submissions/c04b80e3-456b-4fee-8ebe-9a9323fb54a1

import Mathlib
import Definitions.hex_f2.hex_ec.Def_BLTCounting_AccuracySpace_Supplement_CircleApproximation

open BLTCounting.AccuracySpace.Supplement BLTCounting.AccuracySpace

namespace P2M_8645b3cf

open Complex MeasureTheory

lemma asc_half (n : ℕ) :
    (ascPochhammer ℂ n).eval (1/2 : ℂ) = (n.factorial : ℂ) * (n.centralBinom : ℂ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih]
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n : ℂ) + 1) * ((n + 1).centralBinom : ℂ) = 2 * (2 * n + 1) * (n.centralBinom : ℂ) := by
      exact_mod_cast h
    rw [Nat.factorial_succ]
    push_cast
    have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have h'' : ((n : ℂ) + 1) * (n.factorial : ℂ) * ((n + 1).centralBinom : ℂ) =
        (n.factorial : ℂ) * (2 * (2 * n + 1) * (n.centralBinom : ℂ)) := by
      rw [← h']; ring
    rw [h'', pow_succ]
    field_simp
    ring

lemma coeff_eq (n : ℕ) : Ring.choose ((1/2 : ℂ) + n - 1) n = sqrtSeq n := by
  rw [← Ring.multichoose_eq]
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2 : ℂ) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, asc_half, nsmul_eq_mul] at h1
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : Ring.multichoose (1/2 : ℂ) n = (n.centralBinom : ℂ) / 4 ^ n := by
    have := h1
    field_simp at this ⊢
    linear_combination this
  rw [h2, sqrtSeq]
  push_cast
  rfl

lemma sqrt_hasSum (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n => sqrtSeq n * z ^ n) (squareRootFunction z) := by
  have h := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1/2 : ℂ)
  have hz' : z ∈ Metric.eball (0:ℂ) 1 := by
    rw [mem_eball_zero_iff, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff]
    exact_mod_cast hz
  have := h.hasSum hz'
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul, coeff_eq] at this
  have hF : squareRootFunction z = 1 / (1 - z) ^ (1/2 : ℂ) := by
    simp [squareRootFunction, Complex.cpow_neg]
  rw [hF]
  exact this

lemma integral_exp_nat_sub (n k : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (I * ((n:ℂ) - k) * θ) =
      if n = k then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hnk
  · subst hnk
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero]
    rw [intervalIntegral.integral_const]
    simp only [real_smul, mul_one]
    push_cast
    ring
  · have hc : I * ((n:ℂ) - k) ≠ 0 := by
      apply mul_ne_zero I_ne_zero
      rw [sub_ne_zero]
      exact_mod_cast hnk
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (I * ((n:ℂ) - k) * (Real.pi : ℝ)) =
        Complex.exp (I * ((n:ℂ) - k) * ((-Real.pi : ℝ) : ℂ)) := by
      have : I * ((n:ℂ) - k) * (Real.pi : ℝ) =
          I * ((n:ℂ) - k) * ((-Real.pi : ℝ) : ℂ) + (((n:ℤ) - k : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2, sub_self, zero_div]

lemma norm_circlePoint (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ) : ‖circlePoint ρ θ‖ = ρ := by
  rw [circlePoint, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ.le]

lemma norm_sqrtSeq_le (n : ℕ) : ‖sqrtSeq n‖ ≤ 1 := by
  rw [sqrtSeq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow n

lemma continuous_circlePoint (ρ : ℝ) : Continuous (circlePoint ρ) := by
  unfold circlePoint
  fun_prop

lemma sqrt_fourier (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
      squareRootFunction (circlePoint ρ θ) * Complex.exp (-(I * (k:ℂ) * θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * ((ρ : ℂ) ^ k * sqrtSeq k) := by
  set F : ℕ → ℝ → ℂ := fun n θ =>
    sqrtSeq n * (circlePoint ρ θ) ^ n * Complex.exp (-(I * (k:ℂ) * θ)) with hF
  have hlim : ∀ θ : ℝ, HasSum (fun n => F n θ)
      (squareRootFunction (circlePoint ρ θ) * Complex.exp (-(I * (k:ℂ) * θ))) := fun θ =>
    (sqrt_hasSum _ (by rw [norm_circlePoint ρ hρ]; exact hρ1)).mul_right _
  have hbound : ∀ n θ, ‖F n θ‖ ≤ ρ ^ n := by
    intro n θ
    simp only [hF, norm_mul, norm_pow, norm_circlePoint ρ hρ]
    have he : ‖Complex.exp (-(I * (k:ℂ) * θ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [he, mul_one]
    calc ‖sqrtSeq n‖ * ρ ^ n ≤ 1 * ρ ^ n :=
          mul_le_mul_of_nonneg_right (norm_sqrtSeq_le n) (pow_nonneg hρ.le n)
      _ = ρ ^ n := one_mul _
  have hcont : ∀ n, Continuous (F n) := by
    intro n
    simp only [hF]
    have := continuous_circlePoint ρ
    fun_prop
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := -Real.pi) (b := Real.pi) (F := F)
    (f := fun θ => squareRootFunction (circlePoint ρ θ) * Complex.exp (-(I * (k:ℂ) * θ)))
    (fun n _ => ρ ^ n) (fun n => (hcont n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun θ _ => hbound n θ))
    (Filter.Eventually.of_forall (fun θ _ => summable_geometric_of_lt_one hρ.le hρ1))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun θ _ => hlim θ))
  have hFint : ∀ n, ∫ θ in (-Real.pi)..Real.pi, F n θ =
      if n = k then ((2 * Real.pi : ℝ) : ℂ) * ((ρ : ℂ) ^ k * sqrtSeq k) else 0 := by
    intro n
    have hF_eq : ∀ θ : ℝ, F n θ =
        (sqrtSeq n * (ρ:ℂ) ^ n) * Complex.exp (I * ((n:ℂ) - k) * θ) := by
      intro θ
      simp only [hF, circlePoint]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (I * ((n:ℂ) - k) * θ) =
          Complex.exp (n * (I * θ)) * Complex.exp (-(I * k * θ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
    simp_rw [hF_eq]
    rw [intervalIntegral.integral_const_mul, integral_exp_nat_sub]
    split_ifs with hnk
    · subst hnk; ring
    · rw [mul_zero]
  have hsum2 : HasSum (fun n => if n = k then ((2 * Real.pi : ℝ) : ℂ) * ((ρ : ℂ) ^ k * sqrtSeq k)
      else 0) (((2 * Real.pi : ℝ) : ℂ) * ((ρ : ℂ) ^ k * sqrtSeq k)) := hasSum_ite_eq k _
  rw [funext hFint] at hsum
  exact hsum.unique hsum2

end P2M_8645b3cf

open P2M_8645b3cf Complex MeasureTheory in
theorem solution (ρ E : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (g : RatFunc ℂ)
    (hpole : NoPoleOnCircle g ρ) (herr : circleError g ρ ≤ E) :
    IntervalIntegrable (circleErrorIntegrand g ρ) MeasureTheory.volume (-Real.pi) Real.pi ∧
    ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.range N, ‖laurentCoeff g ρ (k : ℤ) - sqrtSeq k‖ ^ 2) ≤
        (ρ ^ (2 * (N - 1)))⁻¹ * E := by
  set r : ℝ → ℂ := fun θ => rationalValue g (circlePoint ρ θ) with hr
  set q : ℝ → ℂ := fun θ => squareRootFunction (circlePoint ρ θ) with hq
  set h : ℝ → ℂ := fun θ => r θ - q θ with hh
  have hcp := continuous_circlePoint ρ
  have hr_cont : Continuous r := by
    have hnum : Continuous (fun θ => g.num.eval (circlePoint ρ θ)) :=
      (Polynomial.continuous _).comp hcp
    have hden : Continuous (fun θ => g.denom.eval (circlePoint ρ θ)) :=
      (Polynomial.continuous _).comp hcp
    have hne : ∀ θ, g.denom.eval (circlePoint ρ θ) ≠ 0 := fun θ =>
      hpole _ (norm_circlePoint ρ hρ θ)
    have : r = fun θ => g.num.eval (circlePoint ρ θ) / g.denom.eval (circlePoint ρ θ) := by
      funext θ
      simp only [hr, rationalValue, RatFunc.eval, Polynomial.eval₂_id]
    rw [this]
    exact hnum.div hden hne
  have hq_cont : Continuous q := by
    have h1 : Continuous (fun θ => 1 - circlePoint ρ θ) := continuous_const.sub hcp
    have hslit : ∀ θ, 1 - circlePoint ρ θ ∈ Complex.slitPlane := by
      intro θ
      have := Complex.mem_slitPlane_of_norm_lt_one (z := -circlePoint ρ θ)
        (by rw [norm_neg, norm_circlePoint ρ hρ]; exact hρ1)
      simpa [sub_eq_add_neg] using this
    have : q = fun θ => (1 - circlePoint ρ θ) ^ (-(1/2 : ℂ)) := rfl
    rw [this]
    exact h1.cpow continuous_const hslit
  have hh_cont : Continuous h := hr_cont.sub hq_cont
  have hint_eq : circleErrorIntegrand g ρ = fun θ => ‖h θ‖ ^ 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [hint_eq]
    exact (hh_cont.norm.pow 2).intervalIntegrable _ _
  · intro N hN
    have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
    have hL2 : MemLp h 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
        hh_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
        rw [isFiniteMeasure_restrict]
        exact measure_Ioc_lt_top.ne
      refine MemLp.of_bound hh_cont.aestronglyMeasurable C ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioc
        (fun x hx => hC x (Set.Ioc_subset_Icc_self hx))
    have hpars := hasSum_sq_fourierCoeffOn hab hL2
    have hRHS : (Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, ‖h x‖ ^ 2 =
        circleError g ρ := by
      rw [circleError, hint_eq, smul_eq_mul]
      congr 1
      ring
    rw [hRHS] at hpars
    have hcoef : ∀ k : ℕ, laurentCoeff g ρ (k : ℤ) - sqrtSeq k =
        ((ρ : ℂ) ^ k)⁻¹ * fourierCoeffOn hab h k := by
      intro k
      have hρk : ((ρ : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne')
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hfour : ∀ x : ℝ, fourier (-(k:ℤ)) (x : AddCircle (Real.pi - -Real.pi)) =
          Complex.exp (-(I * (k:ℂ) * x)) := by
        intro x
        rw [fourier_coe_apply]
        congr 1
        push_cast
        field_simp
        ring
      have hrint : IntervalIntegrable
          (fun x : ℝ => rationalValue g (circlePoint ρ x) * Complex.exp (-(I * (k:ℂ) * x)))
          volume (-Real.pi) Real.pi := by
        apply Continuous.intervalIntegrable
        exact hr_cont.mul (by fun_prop)
      have hqint : IntervalIntegrable
          (fun x : ℝ => squareRootFunction (circlePoint ρ x) * Complex.exp (-(I * (k:ℂ) * x)))
          volume (-Real.pi) Real.pi := by
        apply Continuous.intervalIntegrable
        exact hq_cont.mul (by fun_prop)
      have hint : ∫ x in (-Real.pi)..Real.pi,
          fourier (-(k:ℤ)) (x : AddCircle (Real.pi - -Real.pi)) • h x =
          (∫ x in (-Real.pi)..Real.pi,
            rationalValue g (circlePoint ρ x) * Complex.exp (-(I * (k:ℂ) * x))) -
            ((2 * Real.pi : ℝ) : ℂ) * ((ρ : ℂ) ^ k * sqrtSeq k) := by
        have hpt : ∀ x : ℝ, fourier (-(k:ℤ)) (x : AddCircle (Real.pi - -Real.pi)) • h x =
            rationalValue g (circlePoint ρ x) * Complex.exp (-(I * (k:ℂ) * x)) -
            squareRootFunction (circlePoint ρ x) * Complex.exp (-(I * (k:ℂ) * x)) := by
          intro x
          rw [hfour, smul_eq_mul]
          simp only [hh, hr, hq]
          ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub hrint hqint, sqrt_fourier ρ hρ hρ1 k]
      rw [fourierCoeffOn_eq_integral, hint]
      simp only [laurentCoeff, zpow_natCast, Int.cast_natCast, Complex.real_smul]
      push_cast
      field_simp
      ring
    have hpart : ∑ k ∈ Finset.range N, ‖fourierCoeffOn hab h (k:ℤ)‖ ^ 2 ≤ circleError g ρ := by
      have := sum_le_hasSum ((Finset.range N).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩)
        (fun i _ => by positivity) hpars
      simpa [Finset.sum_map] using this
    have hterm : ∀ k ∈ Finset.range N, ‖laurentCoeff g ρ (k : ℤ) - sqrtSeq k‖ ^ 2 ≤
        (ρ ^ (2 * (N - 1)))⁻¹ * ‖fourierCoeffOn hab h (k:ℤ)‖ ^ 2 := by
      intro k hk
      rw [hcoef k, norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [inv_pow, ← pow_mul, mul_comm k 2]
      apply inv_anti₀ (pow_pos hρ _)
      apply pow_le_pow_of_le_one hρ.le hρ1.le
      have := Finset.mem_range.1 hk
      omega
    calc ∑ k ∈ Finset.range N, ‖laurentCoeff g ρ (k : ℤ) - sqrtSeq k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (ρ ^ (2 * (N - 1)))⁻¹ * ‖fourierCoeffOn hab h (k:ℤ)‖ ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (ρ ^ (2 * (N - 1)))⁻¹ * ∑ k ∈ Finset.range N, ‖fourierCoeffOn hab h (k:ℤ)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (ρ ^ (2 * (N - 1)))⁻¹ * circleError g ρ :=
          mul_le_mul_of_nonneg_left hpart (inv_nonneg.2 (pow_nonneg hρ.le _))
      _ ≤ (ρ ^ (2 * (N - 1)))⁻¹ * E :=
          mul_le_mul_of_nonneg_left herr (inv_nonneg.2 (pow_nonneg hρ.le _))
