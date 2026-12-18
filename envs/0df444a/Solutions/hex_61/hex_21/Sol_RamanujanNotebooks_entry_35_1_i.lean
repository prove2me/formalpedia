-- Prove2me | solution 1 for RamanujanNotebooks.entry_35_1_i
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:45:44.643347+00:00
-- url     : https://prove2.me/submissions/85f72a3c-6dfc-492c-8f22-6b74ea635586

import Mathlib
import Definitions.hex_41.hex_ea.Def_RamanujanNotebooks_shared_thetaPhi

open RamanujanNotebooks

open Real Filter Topology Set MeasureTheory

noncomputable section

private def gaussianTerm (t u : ℝ) (n : ℤ) : ℝ :=
  exp (-π * t * ((n : ℝ) + u) ^ 2)

private def theta (t : ℝ) : ℝ := ∑' n : ℤ, gaussianTerm t 0 n

private lemma gaussian_sum {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Summable (gaussianTerm t u) := by
  refine (HurwitzKernelBounds.summable_f_int 0 u ht).congr fun n => ?_
  simp only [HurwitzKernelBounds.f_int, gaussianTerm, pow_zero, one_mul]
  congr 1
  ring

private lemma theta_pos {t : ℝ} (ht : 0 < t) : 0 < theta t :=
  (gaussian_sum ht 0).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

private lemma theta_limit : Tendsto theta atTop (𝓝 1) := by
  have h : Tendsto theta atTop (𝓝 (∑' n : ℤ, if n = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun t => gaussianTerm t 0)
      (gaussian_sum one_pos 0) ?_ ?_
    · intro n
      by_cases hn : n = 0
      · simp [hn, gaussianTerm]
      simp only [if_neg hn, gaussianTerm, add_zero]
      exact tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr pi_pos)).atBot_mul_const (sq_pos_of_ne_zero (by exact_mod_cast hn)))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht n
      simp only [gaussianTerm, norm_of_nonneg (exp_pos _).le, exp_le_exp, neg_mul, neg_le_neg_iff]
      gcongr
  simpa using h

private def splitInt : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun m => 2 * m) (fun m => 2 * m + 1)
  invFun n := if n % 2 = 0 then .inl (n / 2) else .inr (n / 2)
  left_inv := by
    rintro (m | m) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [if_pos (by omega), Sum.inl.injEq]; omega
    · rw [if_neg (by omega), Sum.inr.injEq]; omega
  right_inv := by
    intro n
    dsimp only
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

-- The diagonals i+j and i-j are either both even or both odd.
private def splitLattice : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2))
    (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun p := if (p.1 + p.2) % 2 = 0 then .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else .inr ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  left_inv := by
    rintro (⟨m, n⟩ | ⟨m, n⟩) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [if_pos (by omega), Sum.inl.injEq, Prod.mk.injEq]; omega
    · rw [if_neg (by omega), Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] <;> omega

private lemma gaussian_square {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasSum (fun p : ℤ × ℤ => gaussianTerm t u p.1 * gaussianTerm t u p.2)
      ((∑' n, gaussianTerm t u n) ^ 2) := by
  have h := gaussian_sum ht u
  rw [sq]
  exact h.hasSum.mul h.hasSum (h.mul_of_nonneg h (fun _ => (exp_pos _).le)
    (fun _ => (exp_pos _).le))

private lemma theta_double {t : ℝ} (ht : 0 < t) :
    theta (2*t) ^ 2 = theta (4*t) ^ 2 + (theta t - theta (4*t)) ^ 2 := by
  have h4 : 0 < 4*t := by positivity
  have h : theta t = theta (4*t) + ∑' n, gaussianTerm (4*t) (1/2) n := by
    apply HasSum.tsum_eq
    apply splitInt.hasSum_iff.mp
    apply HasSum.sum
    · convert! (gaussian_sum h4 0).hasSum using 1
      ext n
      simp [splitInt, gaussianTerm]
      ring
    · convert! (gaussian_sum h4 (1/2)).hasSum using 1
      ext n
      simp [splitInt, gaussianTerm]
      ring
  rw [h, add_sub_cancel_left]
  refine (gaussian_square (show 0 < 2*t by positivity) 0).unique ?_
  apply splitLattice.hasSum_iff.mp
  apply HasSum.sum
  · convert! gaussian_square h4 0 using 1
    ext ⟨m, n⟩
    simp [splitLattice, gaussianTerm, ← exp_add]
    ring
  · convert! gaussian_square h4 (1/2) using 1
    ext ⟨m, n⟩
    simp [splitLattice, gaussianTerm, ← exp_add]
    ring

private def am (t : ℝ) := theta t ^ 2
private def gm (t : ℝ) := (2 * theta (4*t) - theta t) ^ 2

private lemma theta_step {t : ℝ} (ht : 0 < t) :
    am (2*t) = (am t + gm t) / 2 ∧ gm (2*t) = √(am t * gm t) := by
  have hd := theta_double ht
  have hd' := theta_double (show 0 < 2*t by positivity)
  rw [show 2*(2*t) = 4*t by ring] at hd'
  unfold am gm
  constructor
  · linarith
  · have he : (2 * theta (4*(2*t)) - theta (2*t)) ^ 2 =
        theta t * (2 * theta (4*t) - theta t) := by linarith
    rw [← mul_pow, ← he, sqrt_sq (sq_nonneg _)]

private lemma theta_ratio : √2 * gm 1 = am 1 := by
  have hp := Real.tsum_exp_neg_mul_int_sq (show (0 : ℝ) < 1/2 by norm_num)
  have h : theta (1/2) = √2 * theta 2 := by
    rw [← sqrt_eq_rpow, sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_one, one_div_div,
      show -π / (1/2) = -π * 2 by ring] at hp
    simpa only [theta, gaussianTerm, add_zero, div_one] using hp
  have hd := theta_double (show (0 : ℝ) < 1/2 by norm_num)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num, show (4:ℝ)*(1/2) = 2 by norm_num, h] at hd
  have ha := (theta_step one_pos).1
  rw [mul_one] at ha
  have e : am 1 = (4 - 2 * √2) * am 2 := by
    unfold am
    linear_combination hd + theta 2 ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination -2 * √2 * ha - (1 + √2) * e + 2 * am 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma subst_integral {s r : Set ℝ} (hs : MeasurableSet s) (hc : Convex ℝ s)
    {f d : ℝ → ℝ} (hi : f '' s = r) (hd : ∀ x ∈ s, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ s, 0 < d x) (g : ℝ → ℝ) :
    (∫ y in r, g y) = ∫ x in s, d x * g (f x) := by
  have hm := strictMonoOn_of_deriv_pos hc
    (show ContinuousOn f s from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hp x (interior_subset hx))
  rw [← hi, integral_image_eq_integral_deriv_smul_of_monotoneOn hs
    (fun x hx => (hd x hx).hasDerivWithinAt) hm.monotoneOn]
  simp only [smul_eq_mul]

private def kernelAG (a b x : ℝ) := (√((x^2 + a^2) * (x^2 + b^2)))⁻¹

private def periodAG (a b : ℝ) := ∫ x : ℝ, kernelAG a b x

private lemma period_even (a b : ℝ) :
    periodAG a b = 2 * ∫ x in Ioi 0, kernelAG a b x := by
  simpa only [periodAG, kernelAG, sq_abs] using integral_comp_abs (f := kernelAG a b)

-- Gauss's change of variable takes the positive half-line onto the whole line.
private lemma period_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    periodAG ((a+b)/2) (√(a*b)) = periodAG a b := by
  let f := fun x : ℝ => (x - a*b/x)/2
  let d := fun x : ℝ => (x^2 + a*b)/(2*x^2)
  have him : f '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hy : 0 < y + √(y^2 + a*b) := by
      have : -y < √(y^2 + a*b) := lt_sqrt_of_sq_lt (by nlinarith [mul_pos ha hb])
      linarith
    refine ⟨_, hy, ?_⟩
    dsimp [f]
    field_simp
    nlinarith [sq_sqrt (show 0 ≤ y^2 + a*b by positivity)]
  have hd : ∀ x ∈ Ioi 0, HasDerivAt f (d x) x := by
    intro x hx
    change 0 < x at hx
    convert! ((hasDerivAt_id' x).sub ((hasDerivAt_const x (a*b)).div
      (hasDerivAt_id' x) hx.ne')).div_const 2 using 1
    dsimp [d]
    field_simp
    ring
  have hp : ∀ x ∈ Ioi 0, 0 < d x := by
    intro x hx
    change 0 < x at hx
    unfold d
    positivity
  rw [period_even a b, ← integral_const_mul, periodAG, ← setIntegral_univ,
    subst_integral measurableSet_Ioi (convex_Ioi _) him hd hp]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change 0 < x at hx
  have hfac : (f x ^ 2 + ((a+b)/2)^2) * (f x ^ 2 + (√(a*b))^2) =
      (d x / 2)^2 * ((x^2 + a^2) * (x^2 + b^2)) := by
    rw [sq_sqrt (mul_pos ha hb).le]
    dsimp [f, d]
    field_simp
    ring
  have hdx := hp x hx
  unfold kernelAG
  rw [hfac, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  field_simp

private lemma period_limit : Tendsto (fun t => periodAG (am t) (gm t)) atTop (𝓝 π) := by
  have ha : Tendsto am atTop (𝓝 1) := by
    simpa only [one_pow] using! theta_limit.pow 2
  have hb : Tendsto gm atTop (𝓝 1) := by
    have h := theta_limit.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))
    simpa only [mul_one, show (2:ℝ) - 1 = 1 by norm_num, one_pow] using!
      ((h.const_mul 2).sub theta_limit).pow 2
  have hev := (ha.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    (hb.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  have hlim : Tendsto (fun t => periodAG (am t) (gm t)) atTop (𝓝 (periodAG 1 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun t => kernelAG (am t) (gm t)) (f := kernelAG 1 1)
      (fun x => 4 * (1 + x^2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul 4) ?_
    · exact Eventually.of_forall fun t => by unfold kernelAG; fun_prop
    · filter_upwards [hev] with t ht
      obtain ⟨hat, hbt⟩ := ht
      have hat' : 0 < am t := by linarith
      have hbt' : 0 < gm t := by linarith
      refine Eventually.of_forall fun x => ?_
      unfold kernelAG
      rw [norm_of_nonneg (by positivity), ← div_eq_mul_inv, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      apply (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mp
      rw [le_sqrt (by positivity) (by positivity), sq]
      apply mul_le_mul _ _ (by positivity) (by positivity) <;> nlinarith [sq_nonneg x]
    · refine Eventually.of_forall fun x => ?_
      exact (((tendsto_const_nhds.add (ha.pow 2)).mul
        (tendsto_const_nhds.add (hb.pow 2))).sqrt).inv₀ (by positivity)
  have he : periodAG 1 1 = π := by
    rw [← integral_univ_inv_one_add_sq, periodAG]
    congr 1
    ext x
    simp only [kernelAG, one_pow, sqrt_mul_self (show 0 ≤ x^2 + 1 by positivity), add_comm]
  rwa [he] at hlim

private lemma period_value : periodAG (am 1) (gm 1) = π := by
  have h : ∀ n : ℕ, 0 < gm (2^n) ∧
      periodAG (am (2^n)) (gm (2^n)) = periodAG (am 1) (gm 1) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      have hp : 0 < am 1 := sq_pos_of_pos (theta_pos one_pos)
      rw [← theta_ratio] at hp
      exact ⟨pos_of_mul_pos_right hp (sqrt_nonneg _), rfl⟩
    | succ n ih =>
      have ht : (0:ℝ) < 2^n := by positivity
      have ha : 0 < am (2^n) := sq_pos_of_pos (theta_pos ht)
      rw [pow_succ', (theta_step ht).1, (theta_step ht).2]
      exact ⟨sqrt_pos_of_pos (mul_pos ha ih.1), (period_step ha ih.1).trans ih.2⟩
  exact tendsto_nhds_unique tendsto_const_nhds
    ((period_limit.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).congr
      (fun n => (h n).2))

private def betaQuarter (x : ℝ) :=
  x ^ ((1:ℝ)/4 - 1) * (1-x) ^ ((1:ℝ)/2 - 1)

private lemma beta_value :
    Gamma (1/4) * √π = Gamma (3/4) * ∫ x in Ioo (0:ℝ) 1, betaQuarter x := by
  have hb : Complex.betaIntegral (↑((1:ℝ)/4)) (↑((1:ℝ)/2)) =
      ↑(∫ x in Ioo (0:ℝ) 1, betaQuarter x) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [betaQuarter, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  rw [← Gamma_one_half_eq, show (3:ℝ)/4 = 1/4 + 1/2 by norm_num]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add, ← hb]
  exact Complex.Gamma_mul_Gamma_eq_betaIntegral (by rw [Complex.ofReal_re]; norm_num)
    (by rw [Complex.ofReal_re]; norm_num)

private lemma beta_quartic :
    (∫ x in Ioo (0:ℝ) 1, betaQuarter x) = 4 * ∫ y in Ioo (0:ℝ) 1, (√(1-y^4))⁻¹ := by
  have him : (fun y : ℝ => y^4) '' Ioo 0 1 = Ioo 0 1 := by
    refine Subset.antisymm (image_subset_iff.mpr fun y hy =>
      ⟨pow_pos hy.1 _, pow_lt_one₀ hy.1.le hy.2 (by norm_num)⟩) ?_
    intro x hx
    refine ⟨x ^ ((1:ℝ)/4), ⟨rpow_pos_of_pos hx.1 _, rpow_lt_one hx.1.le hx.2
      (by norm_num)⟩, ?_⟩
    dsimp only
    rw [← rpow_mul_natCast hx.1.le]
    norm_num
  have hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x : ℝ => x^4) (4*y^3) y := by
    intro y _
    simpa using! (hasDerivAt_id' y).pow 4
  have hp : ∀ y ∈ Ioo (0:ℝ) 1, 0 < 4*y^3 := fun y hy =>
    mul_pos (by norm_num) (pow_pos hy.1 _)
  rw [subst_integral measurableSet_Ioo (convex_Ioo _ _) him hd hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hy4 : 0 ≤ 1-y^4 := sub_nonneg.mpr (pow_lt_one₀ hy.1.le hy.2 (by norm_num)).le
  have hy0 := hy.1
  rw [betaQuarter, ← rpow_natCast_mul hy.1.le,
    show (↑(4:ℕ):ℝ) * (1/4-1) = -(↑(3:ℕ):ℝ) by norm_num, rpow_neg hy.1.le,
    rpow_natCast, show (1:ℝ)/2-1 = -(1/2) by norm_num, rpow_neg hy4, ← sqrt_eq_rpow]
  field_simp

-- At the self-complementary modulus, y = x / √(x² + a²) gives a quartic.
private lemma period_quartic {a b : ℝ} (ha : 0 < a) (hab : √2 * b = a) :
    2 * a * periodAG a b = √2 * ∫ x in Ioo (0:ℝ) 1, betaQuarter x := by
  let f := fun x : ℝ => x / √(x^2+a^2)
  let d := fun x : ℝ => a^2 / ((x^2+a^2) * √(x^2+a^2))
  have him : f '' Ioi 0 = Ioo 0 1 := by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx => ?_) ?_
    · change 0 < x at hx
      exact ⟨div_pos hx (by positivity), (div_lt_one (by positivity)).mpr
        (lt_sqrt_of_sq_lt (by nlinarith))⟩
    · intro y hy
      have hy0 := hy.1
      have hsq : 0 < 1-y^2 := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by norm_num))
      let x := a*y/√(1-y^2)
      have hx : 0 < x := by unfold x; positivity
      refine ⟨x, hx, ?_⟩
      dsimp only [f]
      apply (sq_eq_sq₀ (by positivity) hy0.le).mp
      rw [div_pow, sq_sqrt (by positivity), div_eq_iff (by positivity)]
      dsimp only [x]
      rw [div_pow, sq_sqrt hsq.le]
      field_simp
      ring
  have hd : ∀ x ∈ Ioi 0, HasDerivAt f (d x) x := by
    intro x _
    have hx : 0 < x^2 + a^2 := by positivity
    have hs : HasDerivAt (fun y : ℝ => y^2+a^2) (2*x) x := by
      simpa using! ((hasDerivAt_id' x).pow 2).add_const (a^2)
    convert! (hasDerivAt_id' x).div (hs.sqrt hx.ne') (by positivity) using 1
    dsimp only [d]
    rw [sq_sqrt hx.le]
    field_simp
    nlinarith [sq_sqrt hx.le]
  have hp : ∀ x ∈ Ioi 0, 0 < d x := by intros; unfold d; positivity
  have hB : a^2 = 2 * b^2 := by rw [← hab, mul_pow, sq_sqrt (by norm_num)]
  have h : a * (∫ x in Ioi 0, kernelAG a b x) =
      √2 * ∫ y in Ioo (0:ℝ) 1, (√(1-y^4))⁻¹ := by
    rw [subst_integral measurableSet_Ioi (convex_Ioi _) him hd hp,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    change 0 < x at hx
    have hx' : 0 < x^2+a^2 := by positivity
    have he : 1 - f x ^ 4 = 2*a^2*(x^2+b^2)/(x^2+a^2)^2 := by
      dsimp only [f]
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul, div_pow, sq_sqrt hx'.le]
      field_simp
      rw [hB]
      ring
    rw [he]
    unfold kernelAG d
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, div_pow, inv_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 2),
      sq_sqrt hx'.le, sq_sqrt (by positivity : 0 ≤ (x^2+a^2)*(x^2+b^2)),
      sq_sqrt (by positivity : 0 ≤ 2*a^2*(x^2+b^2)/(x^2+a^2)^2)]
    field_simp
  rw [period_even, beta_quartic]
  linear_combination 4 * h

private lemma theta_value : theta 1 = π ^ ((1:ℝ)/4) / Gamma (3/4) := by
  have ht := theta_pos (show (0:ℝ) < 1 by norm_num)
  have hg := Gamma_pos_of_pos (show (0:ℝ) < 3/4 by norm_num)
  have hp := period_quartic (show 0 < am 1 from sq_pos_of_pos ht) theta_ratio
  rw [period_value] at hp
  have hr : √2 * Gamma (1/4) * Gamma (3/4) = 2 * π := by
    have h := Gamma_mul_Gamma_one_sub (1/4)
    rw [show (1:ℝ) - 1/4 = 3/4 by norm_num, show π * (1/4) = π/4 by ring,
      sin_pi_div_four, eq_div_iff (by positivity)] at h
    linarith
  have hs : am 1 * Gamma (3/4) ^ 2 = √π := by
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    linear_combination Gamma (3/4) ^ 2 * hp - √2 * Gamma (3/4) * beta_value + √π * hr
  apply (sq_eq_sq₀ ht.le (by positivity)).mp
  rw [div_pow, ← rpow_mul_natCast pi_pos.le, show (1:ℝ)/4 * ↑(2:ℕ) = 1/2 by norm_num,
    ← sqrt_eq_rpow, eq_div_iff (by positivity)]
  exact hs

end

theorem solution:
    (thetaPhi (((Real.exp (-Real.pi)) : ℝ) : ℂ)) =
      (((((Real.pi) ^ ((1 : ℝ) / 4)) / (Real.Gamma ((3 : ℝ) / (4 : ℝ)))) : ℝ) : ℂ) := by
  rw [← theta_value, thetaPhi, theta, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [← Complex.ofReal_pow, ← exp_nat_mul, Nat.cast_pow, Nat.cast_natAbs,
    Int.cast_abs, sq_abs, gaussianTerm, add_zero, mul_one, mul_comm]
