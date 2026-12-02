-- Prove2me | solution 1 for LL_NormMainGrid1201.norm_main_part_grid_ge_pos_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T20:59:50.385183+00:00
-- url     : https://prove2.me/submissions/783302c3-eddd-4064-a385-9f22b5f2ebed

import Mathlib

open Real Complex

section NormGridHelpers

private lemma exp_bound_n6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)| ≤
      |x| ^ 6 * (7 / 4320) := by
  have h := Real.exp_bound hx (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢; linarith [h]

private lemma exp_bound_n5 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
  have h := Real.exp_bound hx (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢; linarith [h]

private lemma exp_neg_sub_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have one_side : ∀ u v : ℝ, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := by
    intro u v huv hv
    have h1 : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h2 : 0 ≤ 1 - Real.exp (u - v) := by linarith [Real.exp_le_one_iff.mpr (by linarith : u - v ≤ 0)]
    have h3 : 1 - Real.exp (u - v) ≤ v - u := by linarith [Real.add_one_le_exp (u - v)]
    have h4 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
    rw [h1]; nlinarith [Real.exp_pos v]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonpos (by linarith)]
    linarith [one_side a b h hb]
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonneg (by linarith)]
    exact one_side b a h ha

private lemma exp_neg_approx {x q e_val ε : ℝ} (hx : x ≤ 0) (hq0 : q ≤ 0) (hq1 : |q| ≤ 1)
    (h : |x - q| + |q| ^ 5 / 100 + |(1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val| ≤ ε) :
    |Real.exp x - e_val| ≤ ε := by
  have h1 := exp_neg_sub_le hx hq0
  have h2 := exp_bound_n5 hq1
  have h3 := abs_add_le (Real.exp q - (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24))
    ((1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val)
  calc |Real.exp x - e_val|
      = |(Real.exp x - Real.exp q) + ((Real.exp q - (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24)) +
          ((1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val))| := by ring_nf
    _ ≤ |Real.exp x - Real.exp q| + |(Real.exp q - (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24)) +
          ((1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) - e_val)| := abs_add_le _ _
    _ ≤ ε := by linarith

private lemma log_bounds_of_exp4 {a lo hi : ℝ} (ha : 0 < a)
    (hlo : Real.exp (lo / 4) ^ 4 < a) (hhi : a < Real.exp (hi / 4) ^ 4) :
    lo < Real.log a ∧ Real.log a < hi := by
  have e4 : ∀ t : ℝ, Real.exp (t / 4) ^ 4 = Real.exp t := fun t => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e4] at hlo hhi
  exact ⟨(Real.lt_log_iff_exp_lt ha).mpr hlo, (Real.log_lt_iff_lt_exp ha).mpr hhi⟩

private lemma log2_bounds : (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log3_bounds : (10985 / 10000 : ℝ) < Real.log 3 ∧ Real.log 3 < 10988 / 10000 := by
  apply log_bounds_of_exp4 (by norm_num)
  · have h := exp_bound_n6 (x := (10985 / 10000 : ℝ) / 4) (by norm_num)
    have h1 : Real.exp ((10985 / 10000 : ℝ) / 4) < 131605 / 100000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((10985 / 10000 : ℝ) / 4) := (Real.exp_pos _).le
    calc Real.exp ((10985 / 10000 : ℝ) / 4) ^ 4 < (131605 / 100000 : ℝ) ^ 4 := by gcongr
      _ < 3 := by norm_num
  · have h := exp_bound_n6 (x := (10988 / 10000 : ℝ) / 4) (by norm_num)
    have h1 : (131610 / 100000 : ℝ) < Real.exp ((10988 / 10000 : ℝ) / 4) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (3 : ℝ) < (131610 / 100000 : ℝ) ^ 4 := by norm_num
      _ < Real.exp ((10988 / 10000 : ℝ) / 4) ^ 4 := by gcongr

private lemma log5_bounds : (16093 / 10000 : ℝ) < Real.log 5 ∧ Real.log 5 < 16096 / 10000 := by
  apply log_bounds_of_exp4 (by norm_num)
  · have h := exp_bound_n6 (x := (16093 / 10000 : ℝ) / 4) (by norm_num)
    have h1 : Real.exp ((16093 / 10000 : ℝ) / 4) < 149534 / 100000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((16093 / 10000 : ℝ) / 4) := (Real.exp_pos _).le
    calc Real.exp ((16093 / 10000 : ℝ) / 4) ^ 4 < (149534 / 100000 : ℝ) ^ 4 := by gcongr
      _ < 5 := by norm_num
  · have h := exp_bound_n6 (x := (16096 / 10000 : ℝ) / 4) (by norm_num)
    have h1 : (149538 / 100000 : ℝ) < Real.exp ((16096 / 10000 : ℝ) / 4) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (5 : ℝ) < (149538 / 100000 : ℝ) ^ 4 := by norm_num
      _ < Real.exp ((16096 / 10000 : ℝ) / 4) ^ 4 := by gcongr

private lemma log7_bounds : (19457 / 10000 : ℝ) < Real.log 7 ∧ Real.log 7 < 19461 / 10000 := by
  apply log_bounds_of_exp4 (by norm_num)
  · have h := exp_bound_n6 (x := (19457 / 10000 : ℝ) / 4) (by norm_num)
    have h1 : Real.exp ((19457 / 10000 : ℝ) / 4) < 162655 / 100000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((19457 / 10000 : ℝ) / 4) := (Real.exp_pos _).le
    calc Real.exp ((19457 / 10000 : ℝ) / 4) ^ 4 < (162655 / 100000 : ℝ) ^ 4 := by gcongr
      _ < 7 := by norm_num
  · have h := exp_bound_n6 (x := (19461 / 10000 : ℝ) / 4) (by norm_num)
    have h1 : (162660 / 100000 : ℝ) < Real.exp ((19461 / 10000 : ℝ) / 4) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (7 : ℝ) < (162660 / 100000 : ℝ) ^ 4 := by norm_num
      _ < Real.exp ((19461 / 10000 : ℝ) / 4) ^ 4 := by gcongr

private lemma norm_exp_I_eq_one (t : ℝ) : ‖Complex.exp ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h1 : ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ =
      ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ := by
    have heq : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
        Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, norm_mul, norm_exp_I_eq_one, one_mul]
  rw [h1]
  have hre : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).re = Real.cos (a - b) - 1 := by simp [Complex.exp_re]
  have him : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).im = Real.sin (a - b) := by simp [Complex.exp_im]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ (a - b) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := a - b), Real.cos_sq_add_sin_sq (a - b)]
  nlinarith [norm_nonneg (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1), sq_abs (a - b), abs_nonneg (a - b)]

private lemma norm_complex_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

private lemma norm_le_one_of_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ‖(a : ℂ) + (b : ℂ) * I‖ ≤ 1 := by
  have hsq : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [sq] using h
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * I)]

private lemma cpow2_step {z w w' : ℂ} {ε δ : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h1 : ‖z - w‖ ≤ ε) (h2 : ‖w ^ 2 - w'‖ ≤ δ) :
    ‖z ^ 2 - w'‖ ≤ 2 * ε + δ := by
  have hsq : ‖z ^ 2 - w ^ 2‖ ≤ 2 * ε := by
    have : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
    rw [this, norm_mul]
    nlinarith [norm_add_le z w, norm_nonneg (z - w), norm_nonneg (z + w)]
  calc ‖z ^ 2 - w'‖ = ‖(z ^ 2 - w ^ 2) + (w ^ 2 - w')‖ := by ring_nf
    _ ≤ ‖z ^ 2 - w ^ 2‖ + ‖w ^ 2 - w'‖ := norm_add_le _ _
    _ ≤ 2 * ε + δ := by linarith

private lemma cis_small_approx {t q c0 s0 ε : ℝ} (hq : |q| ≤ 1)
    (h : |t - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε) :
    ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤ ε := by
  have h1 : ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)‖ ≤ |t - q| := by
    have h0 := norm_exp_I_sub_le (-t) (-q)
    rw [show |-t - -q| = |t - q| by rw [show -t - -q = -(t - q) by ring, abs_neg]] at h0
    simpa using h0
  have h2 : ‖Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤
      |Real.cos q - c0| + |-Real.sin q - s0| := by
    have hle := norm_complex_le_re_im (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))
    simpa [Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg] using hle
  have hc := Real.cos_bound hq; have hs := Real.sin_bound hq
  have h3 : |Real.cos q - c0| ≤ |q| ^ 4 * (5 / 96) + |(1 - q ^ 2 / 2) - c0| := by
    calc |Real.cos q - c0| = |(Real.cos q - (1 - q ^ 2 / 2)) + ((1 - q ^ 2 / 2) - c0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have h4 : |-Real.sin q - s0| ≤ |q| ^ 5 / 100 + |-(q - q ^ 3 / 6) - s0| := by
    calc |-Real.sin q - s0| = |-(Real.sin q - (q - q ^ 3 / 6)) + (-(q - q ^ 3 / 6) - s0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_neg]
      _ ≤ _ := by linarith
  calc ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖
      = ‖(Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)) +
          (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε := by linarith

private lemma cis_16_approx {θ q c0 s0 c1 s1 c2 s2 c3 s3 c4 s4 ε0 ε : ℝ}
    (hq : |q| ≤ 1)
    (h0 : |θ / 16 - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε0)
    (hsq0 : c0 ^ 2 + s0 ^ 2 ≤ 1) (hsq1 : c1 ^ 2 + s1 ^ 2 ≤ 1)
    (hsq2 : c2 ^ 2 + s2 ^ 2 ≤ 1) (hsq3 : c3 ^ 2 + s3 ^ 2 ≤ 1)
    (hstep : 16 * ε0 +
      8 * (|(c0 ^ 2 - s0 ^ 2) - c1| + |2 * c0 * s0 - s1|) +
      4 * (|(c1 ^ 2 - s1 ^ 2) - c2| + |2 * c1 * s1 - s2|) +
      2 * (|(c2 ^ 2 - s2 ^ 2) - c3| + |2 * c2 * s2 - s3|) +
      (|(c3 ^ 2 - s3 ^ 2) - c4| + |2 * c3 * s3 - s4|) ≤ ε) :
    ‖Complex.exp ((-(θ : ℝ) : ℂ) * I) - ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ ε := by
  have heq : ∀ u : ℝ, Complex.exp ((-(u : ℝ) : ℂ) * I) ^ 2 = Complex.exp ((-((2 * u : ℝ)) : ℂ) * I) := fun u => by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsqerr : ∀ a b a' b' : ℝ,
      ‖((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)‖ ≤ |(a ^ 2 - b ^ 2) - a'| + |2 * a * b - b'| := by
    intro a b a' b'
    have hle := norm_complex_le_re_im (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I))
    have hre : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).re = (a ^ 2 - b ^ 2) - a' := by simp [sq]
    have him : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).im = 2 * a * b - b' := by
      simp [sq]; ring
    rwa [hre, him] at hle
  have hz : ∀ u : ℝ, ‖Complex.exp ((-(u : ℝ) : ℂ) * I)‖ ≤ 1 := fun u => by
    simpa using (norm_exp_I_eq_one (-u)).le
  have h1 := cis_small_approx hq h0
  have h2 := cpow2_step (hz (θ / 16)) (norm_le_one_of_sq hsq0) h1 (hsqerr c0 s0 c1 s1)
  rw [heq] at h2
  have h3 := cpow2_step (hz (2 * (θ / 16))) (norm_le_one_of_sq hsq1) h2 (hsqerr c1 s1 c2 s2)
  rw [heq] at h3
  have h4 := cpow2_step (hz (2 * (2 * (θ / 16)))) (norm_le_one_of_sq hsq2) h3 (hsqerr c2 s2 c3 s3)
  rw [heq] at h4
  have h5 := cpow2_step (hz (2 * (2 * (2 * (θ / 16))))) (norm_le_one_of_sq hsq3) h4 (hsqerr c3 s3 c4 s4)
  rw [heq] at h5
  have h16 : 2 * (2 * (2 * (2 * (θ / 16)))) = θ := by ring
  rw [h16] at h5
  linarith

private lemma cis2_approx :
    ‖Complex.exp ((-(3 / 2 * Real.log 2 : ℝ) : ℂ) * I) -
      ((50651 / 100000 : ℝ) + (-86206 / 100000 : ℝ) * I)‖ ≤ 36 / 100000 := by
  have hd : |(3 / 2 * Real.log 2) / 16 - 6498 / 100000| ≤ 3 / 1000000 :=
    abs_le.mpr ⟨by linarith [log2_bounds.1], by linarith [log2_bounds.2]⟩
  exact cis_16_approx (q := 6498 / 100000) (c0 := 99788 / 100000) (s0 := -6493 / 100000)
    (c1 := 99155 / 100000) (s1 := -12958 / 100000) (c2 := 96638 / 100000) (s2 := -25697 / 100000)
    (c3 := 86786 / 100000) (s3 := -49666 / 100000) (c4 := 50651 / 100000) (s4 := -86206 / 100000)
    (ε0 := 18 / 1000000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis3_approx :
    ‖Complex.exp ((-(3 / 2 * Real.log 3 : ℝ) : ℂ) * I) -
      ((-7715 / 100000 : ℝ) + (-99691 / 100000 : ℝ) * I)‖ ≤ 58 / 100000 := by
  have hd : |(3 / 2 * Real.log 3) / 16 - 10300 / 100000| ≤ 16 / 1000000 :=
    abs_le.mpr ⟨by linarith [log3_bounds.1], by linarith [log3_bounds.2]⟩
  exact cis_16_approx (q := 10300 / 100000) (c0 := 99469 / 100000) (s0 := -10282 / 100000)
    (c1 := 97884 / 100000) (s1 := -20455 / 100000) (c2 := 91629 / 100000) (s2 := -40044 / 100000)
    (c3 := 67924 / 100000) (s3 := -73384 / 100000) (c4 := -7715 / 100000) (s4 := -99691 / 100000)
    (ε0 := 3 / 100000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis5_approx :
    ‖Complex.exp ((-(3 / 2 * Real.log 5 : ℝ) : ℂ) * I) -
      ((-74676 / 100000 : ℝ) + (-66465 / 100000 : ℝ) * I)‖ ≤ 97 / 100000 := by
  have hd : |(3 / 2 * Real.log 5) / 16 - 15089 / 100000| ≤ 19 / 1000000 :=
    abs_le.mpr ⟨by linarith [log5_bounds.1], by linarith [log5_bounds.2]⟩
  exact cis_16_approx (q := 15089 / 100000) (c0 := 98862 / 100000) (s0 := -15032 / 100000)
    (c1 := 95477 / 100000) (s1 := -29722 / 100000) (c2 := 82325 / 100000) (s2 := -56755 / 100000)
    (c3 := 35563 / 100000) (s3 := -93447 / 100000) (c4 := -74676 / 100000) (s4 := -66465 / 100000)
    (ε0 := 55 / 1000000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cis7_approx :
    ‖Complex.exp ((-(3 / 2 * Real.log 7 : ℝ) : ℂ) * I) -
      ((-97460 / 100000 : ℝ) + (-22058 / 100000 : ℝ) * I)‖ ≤ 140 / 100000 := by
  have hd : |(3 / 2 * Real.log 7) / 16 - 18243 / 100000| ≤ 21 / 1000000 :=
    abs_le.mpr ⟨by linarith [log7_bounds.1], by linarith [log7_bounds.2]⟩
  exact cis_16_approx (q := 18243 / 100000) (c0 := 98336 / 100000) (s0 := -18142 / 100000)
    (c1 := 93408 / 100000) (s1 := -35680 / 100000) (c2 := 74520 / 100000) (s2 := -66656 / 100000)
    (c3 := 11102 / 100000) (s3 := -99344 / 100000) (c4 := -97460 / 100000) (s4 := -22058 / 100000)
    (ε0 := 83 / 1000000) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_nat_cpow_mul (m n : ℕ) (s : ℂ) :
    (1 / ((m * n : ℕ) : ℂ) ^ s) = (1 / (m : ℂ) ^ s) * (1 / (n : ℂ) ^ s) := by
  have hmC : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
  have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  rw [Nat.cast_mul, hmC, hnC, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
    one_div_mul_one_div]

private lemma inv_nat_cpow_eq {n : ℕ} (hn : 0 < n) (σ t : ℝ) :
    1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
      (((n : ℝ)⁻¹ * Real.exp (-((σ - 1) * Real.log n)) : ℝ) : ℂ) *
        Complex.exp ((-(t * Real.log n) : ℝ) * I) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hnC]
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by simp [Complex.ofReal_log hnR.le]
  rw [hlog]
  have hre : (((n : ℝ)⁻¹ * Real.exp (-((σ - 1) * Real.log n)) : ℝ) : ℂ) =
      Complex.exp (((-(σ * Real.log n) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp]; congr 1
    rw [show (n : ℝ)⁻¹ = Real.exp (-Real.log n) by rw [Real.exp_neg, Real.exp_log hnR], ← Real.exp_add]
    congr 1; ring
  rw [hre, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma norm_inv_nat_cpow_le {n : ℕ} (hn : 0 < n) {σ t : ℝ} (hσ : 1 ≤ σ) :
    ‖1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  rw [one_div, norm_inv, Complex.norm_natCast_cpow_of_pos hn, hre]
  have hle : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hn1 hσ
  rw [Real.rpow_one] at hle
  exact inv_anti₀ hnR hle

private lemma prod_err {a b u v : ℂ} {A B ea eb : ℝ}
    (ha : ‖a‖ ≤ A) (hv : ‖v‖ ≤ B) (h1 : ‖a - u‖ ≤ ea) (h2 : ‖b - v‖ ≤ eb) (hA : 0 ≤ A) :
    ‖a * b - u * v‖ ≤ A * eb + B * ea := by
  have heq : a * b - u * v = a * (b - v) + (a - u) * v := by ring
  rw [heq]
  have hle := norm_add_le (a * (b - v)) ((a - u) * v)
  rw [norm_mul, norm_mul] at hle
  have m1 : ‖a‖ * ‖b - v‖ ≤ A * eb := mul_le_mul ha h2 (norm_nonneg _) hA
  have m2 : ‖a - u‖ * ‖v‖ ≤ ea * B := mul_le_mul h1 hv (norm_nonneg _) (le_trans (norm_nonneg _) h1)
  linarith

private lemma prime_term_approx {n : ℕ} (hn : 0 < n) {σ e_val c4 s4 e_exp e_cis : ℝ}
    (he0 : 0 ≤ e_val) (he1 : e_val ≤ 1) (hc1 : c4 ^ 2 + s4 ^ 2 ≤ 1)
    (h_exp : |Real.exp (-((σ - 1) * Real.log n)) - e_val| ≤ e_exp)
    (h_cis : ‖Complex.exp ((-(3 / 2 * Real.log n : ℝ) : ℂ) * I) - ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ e_cis) :
    ‖1 / (n : ℂ) ^ ((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) -
      ((((n : ℝ)⁻¹ * e_val : ℝ) : ℂ) * ((c4 : ℂ) + (s4 : ℂ) * I))‖ ≤ (e_exp + e_cis) / n ∧
    ‖(((n : ℝ)⁻¹ * e_val : ℝ) : ℂ) * ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rw [inv_nat_cpow_eq hn σ (3 / 2)]
    set r : ℝ := Real.exp (-((σ - 1) * Real.log n))
    set z : ℂ := Complex.exp ((-(3 / 2 * Real.log n) : ℝ) * I)
    set w : ℂ := (c4 : ℂ) + (s4 : ℂ) * I
    have hfac : (((n : ℝ)⁻¹ * r : ℝ) : ℂ) * z - (((n : ℝ)⁻¹ * e_val : ℝ) : ℂ) * w =
        (((n : ℝ)⁻¹ : ℝ) : ℂ) * (((r - e_val : ℝ) : ℂ) * z + (e_val : ℂ) * (z - w)) := by
      push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnR)]
    have hz1 : ‖z‖ = 1 := by simpa [z] using norm_exp_I_eq_one (-(3 / 2 * Real.log n))
    have hcis' : ‖z - w‖ ≤ e_cis := by simpa [z, w] using h_cis
    have hew : e_val * ‖z - w‖ ≤ e_cis :=
      (mul_le_mul he1 hcis' (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    have hsum : ‖((r - e_val : ℝ) : ℂ) * z + (e_val : ℂ) * (z - w)‖ ≤ e_exp + e_cis := by
      calc ‖((r - e_val : ℝ) : ℂ) * z + (e_val : ℂ) * (z - w)‖
          ≤ ‖((r - e_val : ℝ) : ℂ) * z‖ + ‖(e_val : ℂ) * (z - w)‖ := norm_add_le _ _
        _ = |r - e_val| * 1 + e_val * ‖z - w‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg he0, hz1]
        _ ≤ e_exp + e_cis := by linarith
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hnR).le
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hnR.le) he0)]
    have hw1 : ‖(c4 : ℂ) + (s4 : ℂ) * I‖ ≤ 1 := norm_le_one_of_sq hc1
    have hprod : e_val * ‖(c4 : ℂ) + (s4 : ℂ) * I‖ ≤ 1 := by nlinarith [norm_nonneg ((c4 : ℂ) + (s4 : ℂ) * I)]
    rw [mul_assoc, one_div]; exact mul_le_of_le_one_right (inv_pos.mpr hnR).le hprod

private noncomputable def wRe (σ r2 i2 r3 i3 r5 i5 r7 i7 : ℝ) : ℝ :=
  let sr := 1 + r2 + r3 + (r2 ^ 2 - i2 ^ 2) + r5 + (r2 * r3 - i2 * i3) + r7 +
    (r2 ^ 3 - 3 * r2 * i2 ^ 2) + (r3 ^ 2 - i3 ^ 2) + (r2 * r5 - i2 * i5)
  let si := i2 + i3 + 2 * r2 * i2 + i5 + (r2 * i3 + i2 * r3) + i7 +
    (3 * r2 ^ 2 * i2 - i2 ^ 3) + 2 * r3 * i3 + (r2 * i5 + i2 * r5)
  (σ - 1) * sr - (3 / 2) * si + 10 * (r2 * r5 - i2 * i5)

private noncomputable def wIm (σ r2 i2 r3 i3 r5 i5 r7 i7 : ℝ) : ℝ :=
  let sr := 1 + r2 + r3 + (r2 ^ 2 - i2 ^ 2) + r5 + (r2 * r3 - i2 * i3) + r7 +
    (r2 ^ 3 - 3 * r2 * i2 ^ 2) + (r3 ^ 2 - i3 ^ 2) + (r2 * r5 - i2 * i5)
  let si := i2 + i3 + 2 * r2 * i2 + i5 + (r2 * i3 + i2 * r3) + i7 +
    (3 * r2 ^ 2 * i2 - i2 ^ 3) + 2 * r3 * i3 + (r2 * i5 + i2 * r5)
  (σ - 1) * si + (3 / 2) * sr + 10 * (r2 * i5 + i2 * r5)

private lemma norm_main_part_ge_of_primes {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 6 / 5)
    {r2 i2 r3 i3 r5 i5 r7 i7 e2 e3 e5 e7 : ℝ}
    (h2 : ‖1 / (2 : ℂ) ^ ((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - ((r2 : ℂ) + (i2 : ℂ) * I)‖ ≤ e2)
    (hw2 : ‖(r2 : ℂ) + (i2 : ℂ) * I‖ ≤ 1 / 2)
    (h3 : ‖1 / (3 : ℂ) ^ ((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - ((r3 : ℂ) + (i3 : ℂ) * I)‖ ≤ e3)
    (hw3 : ‖(r3 : ℂ) + (i3 : ℂ) * I‖ ≤ 1 / 3)
    (h5 : ‖1 / (5 : ℂ) ^ ((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - ((r5 : ℂ) + (i5 : ℂ) * I)‖ ≤ e5)
    (hw5 : ‖(r5 : ℂ) + (i5 : ℂ) * I‖ ≤ 1 / 5)
    (h7 : ‖1 / (7 : ℂ) ^ ((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) - ((r7 : ℂ) + (i7 : ℂ) * I)‖ ≤ e7)
    (hW : (11 / 10 + ((257 / 30 : ℝ) * e2 + (13 / 3 : ℝ) * e3 + 8 * e5 + 2 * e7)) ^ 2 ≤
      wRe σ r2 i2 r3 i3 r5 i5 r7 i7 ^ 2 + wIm σ r2 i2 r3 i3 r5 i5 r7 i7 ^ 2) :
    11 / 10 ≤ ‖((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ ((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - ((σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
  set s : ℂ := (σ : ℂ) + ((3 / 2 : ℝ) : ℂ) * I
  set a2 : ℂ := 1 / (2 : ℂ) ^ s
  set a3 : ℂ := 1 / (3 : ℂ) ^ s
  set a5 : ℂ := 1 / (5 : ℂ) ^ s
  set a7 : ℂ := 1 / (7 : ℂ) ^ s
  set w2 : ℂ := (r2 : ℂ) + (i2 : ℂ) * I
  set w3 : ℂ := (r3 : ℂ) + (i3 : ℂ) * I
  set w5 : ℂ := (r5 : ℂ) + (i5 : ℂ) * I
  set w7 : ℂ := (r7 : ℂ) + (i7 : ℂ) * I
  have hIcc : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  have hsum : (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ s) =
      1 + a2 + a3 + a2 ^ 2 + a5 + a2 * a3 + a7 + a2 ^ 3 + a3 ^ 2 + a2 * a5 := by
    rw [hIcc]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have h1 : 1 / ((1 : ℕ) : ℂ) ^ s = 1 := by simp
    have h4 : 1 / ((4 : ℕ) : ℂ) ^ s = a2 ^ 2 := by
      simpa [a2, sq] using inv_nat_cpow_mul 2 2 s
    have h6 : 1 / ((6 : ℕ) : ℂ) ^ s = a2 * a3 := by
      simpa [a2, a3] using inv_nat_cpow_mul 2 3 s
    have h8 : 1 / ((8 : ℕ) : ℂ) ^ s = a2 ^ 3 := by
      have h8' := inv_nat_cpow_mul 2 4 s
      rw [show (2 * 4 : ℕ) = 8 by norm_num] at h8'
      rw [h8', h4]; simp only [a2, Nat.cast_ofNat]; ring
    have h9 : 1 / ((9 : ℕ) : ℂ) ^ s = a3 ^ 2 := by
      simpa [a3, sq] using inv_nat_cpow_mul 3 3 s
    have h10 : 1 / ((10 : ℕ) : ℂ) ^ s = a2 * a5 := by
      simpa [a2, a5] using inv_nat_cpow_mul 2 5 s
    rw [h1, h4, h6, h8, h9, h10]; simp only [a2, a3, a5, a7, Nat.cast_ofNat]; ring
  have htail : (10 : ℂ) ^ (1 - s) = 10 * (a2 * a5) := by
    have h10 : 1 / (10 : ℂ) ^ s = a2 * a5 := by
      simpa [a2, a5] using inv_nat_cpow_mul 2 5 s
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (10 : ℂ) ≠ 0), Complex.cpow_one,
      Complex.cpow_neg, ← one_div, h10]
  rw [hsum, htail]
  have ha2 : ‖a2‖ ≤ 1 / 2 := by simpa [a2, s] using norm_inv_nat_cpow_le (n := 2) (by norm_num) (t := 3 / 2) hσ1
  have ha3 : ‖a3‖ ≤ 1 / 3 := by simpa [a3, s] using norm_inv_nat_cpow_le (n := 3) (by norm_num) (t := 3 / 2) hσ1
  have ha2sq : ‖a2 ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg a2]
  have he4 : ‖a2 ^ 2 - w2 ^ 2‖ ≤ e2 := by
    have := prod_err ha2 hw2 h2 h2 (by norm_num)
    simpa [sq] using (by linarith : ‖a2 * a2 - w2 * w2‖ ≤ e2)
  have he6 : ‖a2 * a3 - w2 * w3‖ ≤ (1 / 2 : ℝ) * e3 + (1 / 3 : ℝ) * e2 := prod_err ha2 hw3 h2 h3 (by norm_num)
  have he8 : ‖a2 ^ 3 - w2 ^ 3‖ ≤ (3 / 4 : ℝ) * e2 := by
    have := prod_err ha2sq hw2 he4 h2 (by norm_num)
    rw [show a2 ^ 3 - w2 ^ 3 = a2 ^ 2 * a2 - w2 ^ 2 * w2 by ring]; linarith
  have he9 : ‖a3 ^ 2 - w3 ^ 2‖ ≤ (2 / 3 : ℝ) * e3 := by
    have := prod_err ha3 hw3 h3 h3 (by norm_num)
    simpa [sq] using (by linarith : ‖a3 * a3 - w3 * w3‖ ≤ (2 / 3 : ℝ) * e3)
  have he10 : ‖a2 * a5 - w2 * w5‖ ≤ (1 / 2 : ℝ) * e5 + (1 / 5 : ℝ) * e2 := prod_err ha2 hw5 h2 h5 (by norm_num)
  have hSdiff : ‖(1 + a2 + a3 + a2 ^ 2 + a5 + a2 * a3 + a7 + a2 ^ 3 + a3 ^ 2 + a2 * a5) -
      (1 + w2 + w3 + w2 ^ 2 + w5 + w2 * w3 + w7 + w2 ^ 3 + w3 ^ 2 + w2 * w5)‖ ≤
      (197 / 60 : ℝ) * e2 + (13 / 6 : ℝ) * e3 + (3 / 2 : ℝ) * e5 + e7 := by
    have hsplit : (1 + a2 + a3 + a2 ^ 2 + a5 + a2 * a3 + a7 + a2 ^ 3 + a3 ^ 2 + a2 * a5) -
        (1 + w2 + w3 + w2 ^ 2 + w5 + w2 * w3 + w7 + w2 ^ 3 + w3 ^ 2 + w2 * w5) =
        (a2 - w2) + (a3 - w3) + (a2 ^ 2 - w2 ^ 2) + (a5 - w5) + (a2 * a3 - w2 * w3) +
        (a7 - w7) + (a2 ^ 3 - w2 ^ 3) + (a3 ^ 2 - w3 ^ 2) + (a2 * a5 - w2 * w5) := by ring
    rw [hsplit]
    have t1 := norm_add_le ((a2 - w2) + (a3 - w3) + (a2 ^ 2 - w2 ^ 2) + (a5 - w5) +
      (a2 * a3 - w2 * w3) + (a7 - w7) + (a2 ^ 3 - w2 ^ 3) + (a3 ^ 2 - w3 ^ 2)) (a2 * a5 - w2 * w5)
    have t2 := norm_add_le ((a2 - w2) + (a3 - w3) + (a2 ^ 2 - w2 ^ 2) + (a5 - w5) +
      (a2 * a3 - w2 * w3) + (a7 - w7) + (a2 ^ 3 - w2 ^ 3)) (a3 ^ 2 - w3 ^ 2)
    have t3 := norm_add_le ((a2 - w2) + (a3 - w3) + (a2 ^ 2 - w2 ^ 2) + (a5 - w5) +
      (a2 * a3 - w2 * w3) + (a7 - w7)) (a2 ^ 3 - w2 ^ 3)
    have t4 := norm_add_le ((a2 - w2) + (a3 - w3) + (a2 ^ 2 - w2 ^ 2) + (a5 - w5) +
      (a2 * a3 - w2 * w3)) (a7 - w7)
    have t5 := norm_add_le ((a2 - w2) + (a3 - w3) + (a2 ^ 2 - w2 ^ 2) + (a5 - w5)) (a2 * a3 - w2 * w3)
    have t6 := norm_add_le ((a2 - w2) + (a3 - w3) + (a2 ^ 2 - w2 ^ 2)) (a5 - w5)
    have t7 := norm_add_le ((a2 - w2) + (a3 - w3)) (a2 ^ 2 - w2 ^ 2)
    have t8 := norm_add_le (a2 - w2) (a3 - w3)
    linarith
  have hs1 : ‖s - 1‖ ≤ 2 := by
    have hsq : ‖s - 1‖ ^ 2 ≤ 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (s - 1).re = σ - 1 := by simp [s]
      have him : (s - 1).im = 3 / 2 := by simp [s]
      rw [hre, him]; nlinarith
    nlinarith [norm_nonneg (s - 1)]
  set F : ℂ := (s - 1) * (1 + a2 + a3 + a2 ^ 2 + a5 + a2 * a3 + a7 + a2 ^ 3 + a3 ^ 2 + a2 * a5) + 10 * (a2 * a5)
  set W : ℂ := (s - 1) * (1 + w2 + w3 + w2 ^ 2 + w5 + w2 * w3 + w7 + w2 ^ 3 + w3 ^ 2 + w2 * w5) + 10 * (w2 * w5)
  set E : ℝ := (257 / 30 : ℝ) * e2 + (13 / 3 : ℝ) * e3 + 8 * e5 + 2 * e7
  have hFW : ‖F - W‖ ≤ E := by
    have hEq : F - W = (s - 1) * ((1 + a2 + a3 + a2 ^ 2 + a5 + a2 * a3 + a7 + a2 ^ 3 + a3 ^ 2 + a2 * a5) -
        (1 + w2 + w3 + w2 ^ 2 + w5 + w2 * w3 + w7 + w2 ^ 3 + w3 ^ 2 + w2 * w5)) +
        10 * (a2 * a5 - w2 * w5) := by simp only [F, W]; ring
    rw [hEq]
    have h1 := norm_add_le ((s - 1) * ((1 + a2 + a3 + a2 ^ 2 + a5 + a2 * a3 + a7 + a2 ^ 3 + a3 ^ 2 + a2 * a5) -
        (1 + w2 + w3 + w2 ^ 2 + w5 + w2 * w3 + w7 + w2 ^ 3 + w3 ^ 2 + w2 * w5))) (10 * (a2 * a5 - w2 * w5))
    rw [norm_mul, norm_mul, show ‖(10 : ℂ)‖ = 10 by norm_num] at h1
    have hm1 := mul_le_mul hs1 hSdiff (norm_nonneg _) (by norm_num)
    dsimp only [E]; linarith
  have hE0 : 0 ≤ E := by
    have p2 : 0 ≤ e2 := le_trans (norm_nonneg _) h2
    have p3 : 0 ≤ e3 := le_trans (norm_nonneg _) h3
    have p5 : 0 ≤ e5 := le_trans (norm_nonneg _) h5
    have p7 : 0 ≤ e7 := le_trans (norm_nonneg _) h7
    dsimp only [E]; linarith
  have hWre : W.re = wRe σ r2 i2 r3 i3 r5 i5 r7 i7 := by
    dsimp only [W, s, w2, w3, w5, w7, wRe]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, pow_succ, pow_zero,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hWim : W.im = wIm σ r2 i2 r3 i3 r5 i5 r7 i7 := by
    dsimp only [W, s, w2, w3, w5, w7, wIm]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, pow_succ, pow_zero,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hWnorm : 11 / 10 + E ≤ ‖W‖ := by
    have hsq : (11 / 10 + E) ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hWre, hWim]
      exact hW
    nlinarith [norm_nonneg W]
  have htri : ‖W‖ ≤ ‖F‖ + ‖F - W‖ := by
    calc ‖W‖ = ‖F + -(F - W)‖ := by ring_nf
      _ ≤ ‖F‖ + ‖-(F - W)‖ := norm_add_le _ _
      _ = ‖F‖ + ‖F - W‖ := by rw [norm_neg]
  linarith

end NormGridHelpers


theorem solution :
    11 / 10 ≤ ‖((1 + ((2 : ℕ) : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + ((2 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + ((2 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by
  have hσ : ((1 + ((2 : ℕ) : ℝ) / 20 : ℝ) : ℝ) = 11/10 := by norm_num
  have hx2 : -(((11/10 : ℝ) - 1) * Real.log 2) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by norm_num) (by linarith [log2_bounds.1]))
  have hd2 : |-(((11/10 : ℝ) - 1) * Real.log 2) - (-6931/100000)| ≤ 1/200000 :=
    abs_le.mpr ⟨by linarith [log2_bounds.2], by linarith [log2_bounds.1]⟩
  have he2 : |Real.exp (-(((11/10 : ℝ) - 1) * Real.log 2)) - (11663/12500)| ≤ 1/100000 :=
    exp_neg_approx (q := -6931/100000) hx2 (by norm_num) (by norm_num) (by norm_num at hd2 ⊢; linarith)
  have hp2 := prime_term_approx (n := 2) (by norm_num) (σ := 11/10) (e_val := 11663/12500)
    (c4 := 50651 / 100000) (s4 := -86206 / 100000) (e_exp := 1/100000) (e_cis := 36 / 100000)
    (by norm_num) (by norm_num) (by norm_num) he2 cis2_approx
  have hx3 : -(((11/10 : ℝ) - 1) * Real.log 3) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by norm_num) (by linarith [log3_bounds.1]))
  have hd3 : |-(((11/10 : ℝ) - 1) * Real.log 3) - (-5493/50000)| ≤ 1/50000 :=
    abs_le.mpr ⟨by linarith [log3_bounds.2], by linarith [log3_bounds.1]⟩
  have he3 : |Real.exp (-(((11/10 : ℝ) - 1) * Real.log 3)) - (22399/25000)| ≤ 3/100000 :=
    exp_neg_approx (q := -5493/50000) hx3 (by norm_num) (by norm_num) (by norm_num at hd3 ⊢; linarith)
  have hp3 := prime_term_approx (n := 3) (by norm_num) (σ := 11/10) (e_val := 22399/25000)
    (c4 := -7715 / 100000) (s4 := -99691 / 100000) (e_exp := 3/100000) (e_cis := 58 / 100000)
    (by norm_num) (by norm_num) (by norm_num) he3 cis3_approx
  have hx5 : -(((11/10 : ℝ) - 1) * Real.log 5) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by norm_num) (by linarith [log5_bounds.1]))
  have hd5 : |-(((11/10 : ℝ) - 1) * Real.log 5) - (-8047/50000)| ≤ 1/50000 :=
    abs_le.mpr ⟨by linarith [log5_bounds.2], by linarith [log5_bounds.1]⟩
  have he5 : |Real.exp (-(((11/10 : ℝ) - 1) * Real.log 5)) - (42567/50000)| ≤ 3/100000 :=
    exp_neg_approx (q := -8047/50000) hx5 (by norm_num) (by norm_num) (by norm_num at hd5 ⊢; linarith)
  have hp5 := prime_term_approx (n := 5) (by norm_num) (σ := 11/10) (e_val := 42567/50000)
    (c4 := -74676 / 100000) (s4 := -66465 / 100000) (e_exp := 3/100000) (e_cis := 97 / 100000)
    (by norm_num) (by norm_num) (by norm_num) he5 cis5_approx
  have hx7 : -(((11/10 : ℝ) - 1) * Real.log 7) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by norm_num) (by linarith [log7_bounds.1]))
  have hd7 : |-(((11/10 : ℝ) - 1) * Real.log 7) - (-19459/100000)| ≤ 1/50000 :=
    abs_le.mpr ⟨by linarith [log7_bounds.2], by linarith [log7_bounds.1]⟩
  have he7 : |Real.exp (-(((11/10 : ℝ) - 1) * Real.log 7)) - (82317/100000)| ≤ 3/100000 :=
    exp_neg_approx (q := -19459/100000) hx7 (by norm_num) (by norm_num) (by norm_num at hd7 ⊢; linarith)
  have hp7 := prime_term_approx (n := 7) (by norm_num) (σ := 11/10) (e_val := 82317/100000)
    (c4 := -97460 / 100000) (s4 := -22058 / 100000) (e_exp := 3/100000) (e_cis := 140 / 100000)
    (by norm_num) (by norm_num) (by norm_num) he7 cis7_approx
  have hm := norm_main_part_ge_of_primes (σ := 11/10) (by norm_num) (by norm_num)
    (r2 := 590742613/2500000000) (i2 := -502710289/1250000000)
    (r3 := -34561657/1500000000) (i3 := -2232978709/7500000000)
    (r5 := -794683323/6250000000) (i5 := -565843131/5000000000)
    (r7 := -401130741/3500000000) (i7 := -907874193/35000000000)
    (e2 := 19/100000) (e3 := 21/100000) (e5 := 1/5000) (e7 := 21/100000)
    (le_trans (le_of_eq (by congr 2; push_cast; ring)) (le_trans hp2.1 (by norm_num)))
    (le_trans (le_of_eq (by congr 2; push_cast; ring)) hp2.2)
    (le_trans (le_of_eq (by congr 2; push_cast; ring)) (le_trans hp3.1 (by norm_num)))
    (le_trans (le_of_eq (by congr 2; push_cast; ring)) hp3.2)
    (le_trans (le_of_eq (by congr 2; push_cast; ring)) (le_trans hp5.1 (by norm_num)))
    (le_trans (le_of_eq (by congr 2; push_cast; ring)) hp5.2)
    (le_trans (le_of_eq (by congr 2; push_cast; ring)) (le_trans hp7.1 (by norm_num)))
    (by dsimp [wRe, wIm]; norm_num)
  rw [congrArg ((↑) : ℝ → ℂ) hσ]
  exact hm
