-- Prove2me | solution 1 for SmoothBerr.Supplement.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T08:00:47.929667+00:00
-- url     : https://prove2.me/submissions/e6449e1f-2171-4e84-b258-66680b686e45

import Mathlib

open MeasureTheory Polynomial

private lemma chebT_even_eval_sin (j : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ))).eval (Real.sin θ) =
      (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * θ) := by
  rw [← Real.cos_pi_div_two_sub, Polynomial.Chebyshev.T_real_cos]
  have harg : (((2 * (j : ℤ) : ℤ) : ℝ) * (Real.pi / 2 - θ)) =
      (j : ℝ) * Real.pi - 2 * (j : ℝ) * θ := by
    push_cast; ring
  rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  ring

private lemma dirichlet_cos_sum_mul_sin (m : ℕ) (θ : ℝ) :
    (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * θ)) * Real.sin θ =
      Real.sin ((2 * (m : ℝ) + 1) * θ) := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have htrig : 2 * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ =
        Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) - Real.sin ((2 * (k : ℝ) + 1) * θ) := by
      have h1 : Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) =
          Real.sin (2 * ((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((k + 1 : ℕ) : ℝ) * θ + θ by ring,
          Real.sin_add]
      have h2 : Real.sin ((2 * (k : ℝ) + 1) * θ) =
          Real.sin (2 * ((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        rw [show (2 * (k : ℝ) + 1) * θ = 2 * ((k + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
          Real.sin_sub]
      linarith
    calc (1 + 2 * (∑ j ∈ Finset.Icc 1 k, Real.cos (2 * (j : ℝ) * θ) +
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ))) * Real.sin θ
        = (1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (2 * (j : ℝ) * θ)) * Real.sin θ +
            2 * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by ring
      _ = Real.sin ((2 * (k : ℝ) + 1) * θ) +
            (Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) - Real.sin ((2 * (k : ℝ) + 1) * θ)) := by
          rw [ih, htrig]
      _ = Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) := by ring

private noncomputable def chebR (m : ℕ) : ℝ[X] :=
  Polynomial.C (1 / (2 * (m : ℝ) + 1)) *
    (1 + Polynomial.C 2 * ∑ j ∈ Finset.Icc 1 m,
      Polynomial.C ((-1 : ℝ) ^ j) * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ)))

private lemma natDegree_chebR_le (m : ℕ) : (chebR m).natDegree ≤ 2 * m := by
  unfold chebR
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  rw [Polynomial.natDegree_one, max_eq_right (Nat.zero_le _)]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.natDegree_T]
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have habs : (2 * (j : ℤ)).natAbs = 2 * j := by omega
  omega

private lemma eval_chebR_sin (m : ℕ) (θ : ℝ) :
    (chebR m).eval (Real.sin θ) =
      (1 / (2 * (m : ℝ) + 1)) * (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * θ)) := by
  unfold chebR
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_finsetSum]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chebT_even_eval_sin]
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * θ))
      = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * Real.cos (2 * (j : ℝ) * θ) := by ring
    _ = Real.cos (2 * (j : ℝ) * θ) := by rw [hsq, one_mul]

private lemma eval_chebR_zero (m : ℕ) : (chebR m).eval 0 = 1 := by
  have h0 := eval_chebR_sin m 0
  rw [Real.sin_zero] at h0
  rw [h0]
  simp only [mul_zero, Real.cos_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one]
  have hC : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [one_div, inv_mul_eq_one₀ hC]
  ring

private lemma eval_chebR_sin_mul (m : ℕ) (θ : ℝ) :
    (chebR m).eval (Real.sin θ) * ((2 * (m : ℝ) + 1) * Real.sin θ) =
      Real.sin ((2 * (m : ℝ) + 1) * θ) := by
  rw [eval_chebR_sin]
  have hC : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  calc (1 / (2 * (m : ℝ) + 1)) * (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * θ)) *
        ((2 * (m : ℝ) + 1) * Real.sin θ)
      = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1)) *
          ((1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * θ)) * Real.sin θ) := by ring
    _ = 1 * Real.sin ((2 * (m : ℝ) + 1) * θ) := by
        rw [div_self hC, dirichlet_cos_sum_mul_sin]
    _ = Real.sin ((2 * (m : ℝ) + 1) * θ) := one_mul _

private lemma abs_eval_chebR_le_one (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebR m).eval x| ≤ 1 := by
  set θ := Real.arcsin x
  have hsin : Real.sin θ = x := Real.sin_arcsin hx.1 hx.2
  rw [← hsin, eval_chebR_sin]
  have hC : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hC)]
  rw [one_div, inv_mul_le_one₀ hC]
  calc |1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * θ)|
      ≤ |(1 : ℝ)| + |2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * θ)| := abs_add_le _ _
    _ = 1 + 2 * |∑ j ∈ Finset.Icc 1 m, Real.cos (2 * (j : ℝ) * θ)| := by
        rw [abs_of_pos zero_lt_one, abs_mul, abs_of_pos two_pos]
    _ ≤ 1 + 2 * ∑ j ∈ Finset.Icc 1 m, |Real.cos (2 * (j : ℝ) * θ)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 + 2 * ∑ _j ∈ Finset.Icc 1 m, (1 : ℝ) := by
        gcongr with j _
        exact Real.abs_cos_le_one _
    _ = 2 * (m : ℝ) + 1 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        ring

private lemma sq_C_mul_x_mul_eval_chebR_sq_le_one (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (2 * (m : ℝ) + 1) ^ 2 * x ^ 2 * ((chebR m).eval x) ^ 2 ≤ 1 := by
  set θ := Real.arcsin x
  have hsin : Real.sin θ = x := Real.sin_arcsin hx.1 hx.2
  have hmul : (chebR m).eval x * ((2 * (m : ℝ) + 1) * x) = Real.sin ((2 * (m : ℝ) + 1) * θ) := by
    rw [← hsin]; exact eval_chebR_sin_mul m θ
  calc (2 * (m : ℝ) + 1) ^ 2 * x ^ 2 * ((chebR m).eval x) ^ 2
      = ((chebR m).eval x * ((2 * (m : ℝ) + 1) * x)) ^ 2 := by ring
    _ = (Real.sin ((2 * (m : ℝ) + 1) * θ)) ^ 2 := by rw [hmul]
    _ ≤ 1 := Real.sin_sq_le_one _

private lemma lintegral_pigeonhole_pair {ε : ℝ} (_hε : 0 < ε) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (p₁ p₂ : ℝ[X]) (hd₁ : p₁.natDegree ≤ ⌈5 / ε⌉₊) (hd₂ : p₂.natDegree ≤ ⌈5 / ε⌉₊)
    (hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (x * p₁.eval x - 1) ^ 2 + (x * p₂.eval x - 1) ^ 2 ≤
        ε ^ 2 * (p₁.eval x ^ 2 + p₂.eval x ^ 2)) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌈5 / ε⌉₊ ∧
      ∫⁻ x, ENNReal.ofReal ((x * p.eval x - 1) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε ^ 2) * ∫⁻ x, ENNReal.ofReal (p.eval x ^ 2) ∂μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1 := ae_iff.mpr hμ
  let fL₁ : ℝ → ℝ := fun x => (x * p₁.eval x - 1) ^ 2
  let fL₂ : ℝ → ℝ := fun x => (x * p₂.eval x - 1) ^ 2
  let fR₁ : ℝ → ℝ := fun x => p₁.eval x ^ 2
  let fR₂ : ℝ → ℝ := fun x => p₂.eval x ^ 2
  have hcL₁ : Continuous fL₁ := ((continuous_id.mul p₁.continuous).sub continuous_const).pow 2
  have hcL₂ : Continuous fL₂ := ((continuous_id.mul p₂.continuous).sub continuous_const).pow 2
  have hcR₁ : Continuous fR₁ := p₁.continuous.pow 2
  have hcR₂ : Continuous fR₂ := p₂.continuous.pow 2
  set L₁ := ∫⁻ x, ENNReal.ofReal (fL₁ x) ∂μ
  set L₂ := ∫⁻ x, ENNReal.ofReal (fL₂ x) ∂μ
  set R₁ := ENNReal.ofReal (ε ^ 2) * ∫⁻ x, ENNReal.ofReal (fR₁ x) ∂μ
  set R₂ := ENNReal.ofReal (ε ^ 2) * ∫⁻ x, ENNReal.ofReal (fR₂ x) ∂μ
  have hsum_le : L₁ + L₂ ≤ R₁ + R₂ := by
    have hmL₁ : Measurable (fun x => ENNReal.ofReal (fL₁ x)) :=
      (ENNReal.continuous_ofReal.comp hcL₁).measurable
    have hmR₁ : Measurable (fun x => ENNReal.ofReal (fR₁ x)) :=
      (ENNReal.continuous_ofReal.comp hcR₁).measurable
    have hmR₂ : Measurable (fun x => ENNReal.ofReal (fR₂ x)) :=
      (ENNReal.continuous_ofReal.comp hcR₂).measurable
    have haddL : L₁ + L₂ = ∫⁻ x, ENNReal.ofReal (fL₁ x + fL₂ x) ∂μ := by
      rw [← lintegral_add_left hmL₁]
      refine lintegral_congr_ae (ae_of_all μ fun x => ?_)
      exact (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
    have haddR : R₁ + R₂ =
        ∫⁻ x, ENNReal.ofReal (ε ^ 2 * (fR₁ x + fR₂ x)) ∂μ := by
      dsimp [R₁, R₂]
      rw [← mul_add, ← lintegral_add_left hmR₁]
      refine Eq.trans (lintegral_const_mul (ENNReal.ofReal (ε ^ 2)) (hmR₁.add hmR₂)).symm ?_
      refine lintegral_congr_ae (ae_of_all μ fun x => ?_)
      simp only [Pi.add_apply]
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg ε)]
    rw [haddL, haddR]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x hx
    exact ENNReal.ofReal_le_ofReal (hpt x hx)
  by_cases h1 : L₁ ≤ R₁
  · exact ⟨p₁, hd₁, h1⟩
  · have h1gt : R₁ < L₁ := lt_of_not_ge h1
    by_cases h2 : L₂ ≤ R₂
    · exact ⟨p₂, hd₂, h2⟩
    · have h2gt : R₂ < L₂ := lt_of_not_ge h2
      exfalso
      have hstrict : R₁ + R₂ < L₁ + L₂ := ENNReal.add_lt_add h1gt h2gt
      exact (not_le_of_gt hstrict) hsum_le

private lemma cheb_pair_for_m {ε : ℝ} (hε : 0 < ε) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (m : ℕ)
    (hm_deg : 4 * m ≤ ⌈5 / ε⌉₊) (hm_eps : 4 / (2 * (m : ℝ) + 1) ^ 2 ≤ ε ^ 2) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌈5 / ε⌉₊ ∧
      ∫⁻ x, ENNReal.ofReal ((x * p.eval x - 1) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε ^ 2) * ∫⁻ x, ENNReal.ofReal (p.eval x ^ 2) ∂μ := by
  let Cval : ℝ := 2 * (m : ℝ) + 1
  have hCpos : 0 < Cval := by dsimp [Cval]; positivity
  let q : ℝ[X] := (chebR m) ^ 2
  let u : ℝ[X] := (1 - q).divX
  let p₁ : ℝ[X] := u + Polynomial.C Cval * q
  let p₂ : ℝ[X] := u - Polynomial.C Cval * q
  have hq_deg : q.natDegree ≤ 4 * m := by
    dsimp [q]
    refine Polynomial.natDegree_pow_le.trans ?_
    have hm2 := natDegree_chebR_le m
    omega
  have hu_deg : u.natDegree ≤ 4 * m := by
    refine Polynomial.natDegree_divX_le.trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one, max_eq_right (Nat.zero_le _)]
    exact hq_deg
  have hp₁_deg : p₁.natDegree ≤ ⌈5 / ε⌉₊ := by
    refine le_trans ?_ hm_deg
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    exact max_le hu_deg ((Polynomial.natDegree_C_mul_le _ _).trans hq_deg)
  have hp₂_deg : p₂.natDegree ≤ ⌈5 / ε⌉₊ := by
    refine le_trans ?_ hm_deg
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    exact max_le hu_deg ((Polynomial.natDegree_C_mul_le _ _).trans hq_deg)
  have hq_zero : (1 - q).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_one]
    dsimp [q]
    rw [Polynomial.eval_pow, eval_chebR_zero, one_pow, sub_self]
  have hu_id : X * u = 1 - q := by
    have hdiv := Polynomial.X_mul_divX_add (1 - q)
    rwa [hq_zero, map_zero, add_zero] at hdiv
  refine lintegral_pigeonhole_pair hε μ hμ p₁ p₂ hp₁_deg hp₂_deg fun x hx => ?_
  have hxu : x * u.eval x = 1 - q.eval x := by
    have h1 := congrArg (Polynomial.eval x) hu_id
    simpa [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one] using h1
  have hq0 : 0 ≤ q.eval x := by
    dsimp [q]; rw [Polynomial.eval_pow]; exact sq_nonneg _
  have hq1 : q.eval x ≤ 1 := by
    dsimp [q]; rw [Polynomial.eval_pow]
    have hrx : |(chebR m).eval x| ≤ 1 := abs_eval_chebR_le_one m hx
    have hrx_sq : ((chebR m).eval x) ^ 2 ≤ 1 := by
      have hsq : |(chebR m).eval x| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg ((chebR m).eval x)]
      rwa [sq_abs, one_pow] at hsq
    exact hrx_sq
  have hCxq : Cval ^ 2 * x ^ 2 * q.eval x ≤ 1 := by
    dsimp [Cval, q]; rw [Polynomial.eval_pow]
    exact sq_C_mul_x_mul_eval_chebR_sq_le_one m hx
  set qx := q.eval x
  set ux := u.eval x
  have hL_eq : (x * p₁.eval x - 1) ^ 2 + (x * p₂.eval x - 1) ^ 2 =
      2 * (1 + Cval ^ 2 * x ^ 2) * qx ^ 2 := by
    have hp₁e : p₁.eval x = ux + Cval * qx := by simp [p₁, ux, qx]
    have hp₂e : p₂.eval x = ux - Cval * qx := by simp [p₂, ux, qx]
    rw [hp₁e, hp₂e]
    have h1 : x * (ux + Cval * qx) - 1 = (Cval * x - 1) * qx := by linear_combination hxu
    have h2 : x * (ux - Cval * qx) - 1 = (-Cval * x - 1) * qx := by linear_combination hxu
    rw [h1, h2]; ring
  have hR_eq : (p₁.eval x) ^ 2 + (p₂.eval x) ^ 2 = 2 * (ux ^ 2 + Cval ^ 2 * qx ^ 2) := by
    have hp₁e : p₁.eval x = ux + Cval * qx := by simp [p₁, ux, qx]
    have hp₂e : p₂.eval x = ux - Cval * qx := by simp [p₂, ux, qx]
    rw [hp₁e, hp₂e]; ring
  rw [hL_eq, hR_eq]
  have hcore : (1 + Cval ^ 2 * x ^ 2) * qx ^ 2 ≤ (4 / Cval ^ 2) * ux ^ 2 + 4 * qx ^ 2 := by
    by_cases hhalf : (1 / 2 : ℝ) ≤ qx
    · have hCx_le : Cval ^ 2 * x ^ 2 ≤ 2 := by
        nlinarith [mul_nonneg (sq_nonneg Cval) (sq_nonneg x)]
      have hterm1 : (1 + Cval ^ 2 * x ^ 2) * qx ^ 2 ≤ 4 * qx ^ 2 := by
        nlinarith [sq_nonneg qx]
      have hterm2 : 0 ≤ (4 / Cval ^ 2) * ux ^ 2 := by positivity
      linarith
    · have h1q : 1 / 2 < 1 - qx := by linarith
      have hxux : 1 / 4 ≤ (x * ux) ^ 2 := by nlinarith
      have hx_ne : x ≠ 0 := by
        intro hx0; rw [hx0, zero_mul] at hxu; linarith
      have hCxpos : 0 < Cval ^ 2 * x ^ 2 := by positivity
      have hsq_bnd : (Cval ^ 2 * x ^ 2 * qx) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Cval) (sq_nonneg x)) hq0]
      have hmain : (Cval ^ 2 * x ^ 2) * (Cval ^ 2 * x ^ 2 * qx ^ 2) ≤ 4 * x ^ 2 * ux ^ 2 := by
        calc (Cval ^ 2 * x ^ 2) * (Cval ^ 2 * x ^ 2 * qx ^ 2)
            = (Cval ^ 2 * x ^ 2 * qx) ^ 2 := by ring
          _ ≤ 1 := hsq_bnd
          _ ≤ 4 * x ^ 2 * ux ^ 2 := by linarith [show (x * ux) ^ 2 = x ^ 2 * ux ^ 2 by ring]
      have hCqx : Cval ^ 2 * x ^ 2 * qx ^ 2 ≤ (4 / Cval ^ 2) * ux ^ 2 := by
        have hdiv : Cval ^ 2 * x ^ 2 * qx ^ 2 ≤ (4 * x ^ 2 * ux ^ 2) / (Cval ^ 2 * x ^ 2) :=
          (le_div_iff₀ hCxpos).mpr (by linarith)
        have hsimp : (4 * x ^ 2 * ux ^ 2) / (Cval ^ 2 * x ^ 2) = (4 / Cval ^ 2) * ux ^ 2 := by
          field_simp [hCpos.ne', hx_ne]
        rwa [hsimp] at hdiv
      nlinarith [sq_nonneg qx]
  calc 2 * (1 + Cval ^ 2 * x ^ 2) * qx ^ 2
      = 2 * ((1 + Cval ^ 2 * x ^ 2) * qx ^ 2) := by ring
    _ ≤ 2 * ((4 / Cval ^ 2) * ux ^ 2 + 4 * qx ^ 2) := by linarith
    _ = (4 / Cval ^ 2) * (2 * (ux ^ 2 + Cval ^ 2 * qx ^ 2)) := by
        field_simp [hCpos.ne']
    _ ≤ ε ^ 2 * (2 * (ux ^ 2 + Cval ^ 2 * qx ^ 2)) := by
        refine mul_le_mul_of_nonneg_right hm_eps ?_
        positivity

theorem solution (ε : ℝ) (hε : 0 < ε) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌈5 / ε⌉₊ ∧
      ∫⁻ x, ENNReal.ofReal ((x * p.eval x - 1) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε ^ 2) * ∫⁻ x, ENNReal.ofReal (p.eval x ^ 2) ∂μ := by
  by_cases hbig : Real.sqrt 2 ≤ ε
  · refine lintegral_pigeonhole_pair hε μ hμ 1 (-1) (by simp) (by simp) fun x hx => ?_
    simp only [Polynomial.eval_one, Polynomial.eval_neg]
    have h2le : 2 ≤ ε ^ 2 := by
      calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt zero_le_two).symm
        _ ≤ ε ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith
  · have hlt_sqrt2 : ε < Real.sqrt 2 := lt_of_not_ge hbig
    have hlt_three_halves : ε < 3 / 2 := by
      refine hlt_sqrt2.trans ?_
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    by_cases hm1 : 2 / 3 ≤ ε
    · refine cheb_pair_for_m hε μ hμ 1 ?_ ?_
      · have h5e : (3 : ℝ) < 5 / ε := by
          rw [lt_div_iff₀ hε]
          linarith
        by_contra hlt
        have hle3 : ⌈5 / ε⌉₊ ≤ 3 := by omega
        have hle3r : 5 / ε ≤ ((3 : ℕ) : ℝ) := Nat.ceil_le.mp hle3
        norm_num at hle3r
        linarith
      · norm_num
        nlinarith
    · have hlt23 : ε < 2 / 3 := lt_of_not_ge hm1
      by_cases hm2 : 1 / 2 < ε
      · refine cheb_pair_for_m hε μ hμ 2 ?_ ?_
        · have h5e : (7 : ℝ) < 5 / ε := by
            rw [lt_div_iff₀ hε]
            linarith
          by_contra hlt
          have hle7 : ⌈5 / ε⌉₊ ≤ 7 := by omega
          have hle7r : 5 / ε ≤ ((7 : ℕ) : ℝ) := Nat.ceil_le.mp hle7
          norm_num at hle7r
          linarith
        · norm_num
          nlinarith
      · have hle12 : ε ≤ 1 / 2 := le_of_not_gt hm2
        set m : ℕ := ⌈1 / ε - 1 / 2⌉₊
        refine cheb_pair_for_m hε μ hμ m ?_ ?_
        · have hpos_arg : 0 < 1 / ε - 1 / 2 := by
            have h1e : 2 ≤ 1 / ε := by
              rw [le_div_iff₀ hε]; linarith
            linarith
          have hm_lt : (m : ℝ) < 1 / ε - 1 / 2 + 1 := Nat.ceil_lt_add_one hpos_arg.le
          have h1e : 2 ≤ 1 / ε := by
            rw [le_div_iff₀ hε]; linarith
          have h4m_lt : ((4 * m : ℕ) : ℝ) < 5 / ε := by
            push_cast
            calc 4 * (m : ℝ) < 4 * (1 / ε - 1 / 2 + 1) := by linarith
              _ = 4 / ε + 2 := by ring
              _ ≤ 4 / ε + 1 / ε := by linarith
              _ = 5 / ε := by ring
          by_contra hlt
          have hceil_lt : ⌈5 / ε⌉₊ < 4 * m := Nat.lt_of_not_ge hlt
          have h5e_le : 5 / ε ≤ (⌈5 / ε⌉₊ : ℝ) := Nat.le_ceil _
          have hceil_r : (⌈5 / ε⌉₊ : ℝ) < ((4 * m : ℕ) : ℝ) := by exact_mod_cast hceil_lt
          linarith
        · have hceil_m : 1 / ε - 1 / 2 ≤ (m : ℝ) := Nat.le_ceil _
          have h2_le : 2 ≤ ε * (2 * (m : ℝ) + 1) := by
            have h2div : 2 / ε ≤ 2 * (m : ℝ) + 1 := by
              rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring]
              linarith
            exact (div_le_iff₀ hε).mp h2div |>.trans_eq (by ring)
          have hCpos : 0 < 2 * (m : ℝ) + 1 := by positivity
          rw [div_le_iff₀ (sq_pos_of_pos hCpos)]
          nlinarith
