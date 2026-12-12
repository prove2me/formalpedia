-- Prove2me | solution 1 for BroughanRH.spira
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:35:51.3435+00:00
-- url     : https://prove2.me/submissions/a9e0b341-bcda-49fa-9a03-7cb8a5834631

import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_4d.hex_24.Thm_Complex_hasSum_one_div_add_one_sub_one_div_add_eq_digamma_add_eulerMascheroniConstant

open scoped Topology
open Filter Set MeasureTheory Complex

namespace SpiraProof

noncomputable section

private def height : ℝ := 6.29073

private def kernel (t x : ℝ) : ℝ := x / (x ^ 2 + t ^ 2)

private lemma kernel_deriv (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (kernel t) ((t ^ 2 - x ^ 2) / (x ^ 2 + t ^ 2) ^ 2) x := by
  unfold kernel
  have hd : HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (t ^ 2)
  convert (hasDerivAt_id x).div hd (by positivity : x ^ 2 + t ^ 2 ≠ 0) using 1 <;> try rfl
  change (t ^ 2 - x ^ 2) / (x ^ 2 + t ^ 2) ^ 2 =
    (1 * (x ^ 2 + t ^ 2) - x * (2 * x)) / (x ^ 2 + t ^ 2) ^ 2
  ring

private lemma kernel_convex {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (Ici ((26/15) * t)) (kernel t) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (fun x _ => (kernel_deriv t x ht).continuousAt.continuousWithinAt)
    (fun x _ => (kernel_deriv t x ht).hasDerivWithinAt)
    (f'' := fun x => 2 * x * (x ^ 2 - 3 * t ^ 2) / (x ^ 2 + t ^ 2) ^ 3) ?_ ?_
  · intro x _
    have hd : HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const (t ^ 2)
    have hnum : HasDerivAt (fun y : ℝ => t ^ 2 - y ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_sub (t ^ 2)
    apply HasDerivAt.hasDerivWithinAt
    convert hnum.div (hd.pow 2) (by positivity : (x ^ 2 + t ^ 2) ^ 2 ≠ 0) using 1 <;> try rfl
    change _ = ((-(2 * x)) * (x ^ 2 + t ^ 2) ^ 2 -
      (t ^ 2 - x ^ 2) * (2 * (x ^ 2 + t ^ 2) ^ 1 * (2 * x))) / ((x ^ 2 + t ^ 2) ^ 2) ^ 2
    field_simp
    ring
  · intro x hx
    have hx' : (26/15) * t ≤ x := interior_subset hx
    have hxt : 0 ≤ x - (26/15) * t := sub_nonneg.mpr hx'
    have hxp : 0 ≤ x + (26/15) * t := by linarith
    have hsq : 0 ≤ x ^ 2 - 3 * t ^ 2 := by nlinarith [mul_nonneg hxt hxp, sq_nonneg t]
    have hx0 : 0 ≤ x := by linarith
    positivity

private lemma midpoint_le_integral {f : ℝ → ℝ} {a : ℝ} (h : ConvexOn ℝ (Icc a (a + 1)) f)
    (hc : ∀ x : ℝ, ContinuousAt f x) :
    f (a + 1 / 2) ≤ ∫ y in a..(a + 1), f y := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr hc
  have hcg : Continuous (fun y : ℝ => f (2 * a + 1 - y)) := hcf.comp (by fun_prop)
  have hfi := hcf.intervalIntegrable (μ := volume) a (a + 1)
  have hgi := hcg.intervalIntegrable (μ := volume) a (a + 1)
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
    (continuous_const.intervalIntegrable (μ := volume) a (a + 1) :
      IntervalIntegrable (fun _ => 2 * f (a + 1 / 2)) volume a (a + 1)) (hfi.add hgi)
    (fun y hy => show 2 * f (a + 1 / 2) ≤ f y + f (2 * a + 1 - y) from by
      have hz : 2 * a + 1 - y ∈ Icc a (a + 1) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hv := h.2 hy hz (show (0 : ℝ) ≤ 1/2 by norm_num)
        (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
      simp only [smul_eq_mul] at hv
      rw [show (1/2 : ℝ) * y + (1/2) * (2 * a + 1 - y) = a + 1/2 by ring] at hv
      linarith)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hfi hgi] at hm
  have hr := intervalIntegral.integral_comp_sub_left (a := a) (b := a + 1) f (2 * a + 1)
  rw [show 2 * a + 1 - (a + 1) = a by ring, show 2 * a + 1 - a = a + 1 by ring] at hr
  rw [hr] at hm
  simp [smul_eq_mul] at hm
  linarith

private lemma hasDerivAt_log_sq (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y => (1 / 2 : ℝ) * Real.log (y ^ 2 + t ^ 2)) (kernel t x) x := by
  have h := (((hasDerivAt_id x).pow 2).add_const (t ^ 2)).log (show x ^ 2 + t ^ 2 ≠ 0 by positivity)
  convert h.const_mul (1/2 : ℝ) using 1 <;> try rfl
  change kernel t x = (1/2 : ℝ) * ((2 * x ^ 1 * 1) / (x ^ 2 + t ^ 2))
  unfold kernel
  ring

private lemma tail_bound {t a : ℝ} (ht : 0 < t) (ha : (26/15) * t ≤ a) (n : ℕ) :
    (∑ k ∈ Finset.range n, kernel t (a + 1/2 + k)) ≤
      (1/2 : ℝ) * Real.log ((a + n) ^ 2 + t ^ 2) - (1/2 : ℝ) * Real.log (a ^ 2 + t ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hv : Icc (a + (n : ℝ)) (a + n + 1) ⊆ Ici ((26/15) * t) := by
      intro x hx
      show (26/15) * t ≤ x
      linarith [hx.1]
    have h := midpoint_le_integral ((kernel_convex ht).subset hv (convex_Icc ..))
      (fun x => (kernel_deriv t x ht).continuousAt)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a + (n : ℝ)) (b := a + (n : ℝ) + 1)
      (fun x _ => hasDerivAt_log_sq t x ht)
      ((continuous_iff_continuousAt.mpr fun x => (kernel_deriv t x ht).continuousAt).intervalIntegrable ..)
    rw [he, show a + (n : ℝ) + 1/2 = a + 1/2 + n by ring] at h
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    linarith

private def ray (t x : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

@[simp] private lemma ray_re (t x : ℝ) : (ray t x).re = x := by simp [ray, mul_re]
@[simp] private lemma ray_im (t x : ℝ) : (ray t x).im = t := by simp [ray, mul_im]

private lemma inv_re_ray (t x : ℝ) : (1 / ray t x).re = kernel t x := by
  simp [one_div, Complex.inv_re, Complex.normSq_apply, kernel, pow_two]

private lemma cast_harmonic (n : ℕ) : (harmonic n : ℝ) =
    ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => simp [harmonic_succ, Finset.sum_range_succ, ih, one_div]

private lemma digamma_limit {t x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => Real.log n - ∑ k ∈ Finset.range n, kernel t (x + k))
      atTop (𝓝 (digamma (ray t x)).re) := by
  have h := (Complex.hasSum_one_div_add_one_sub_one_div_add_eq_digamma_add_eulerMascheroniConstant
    (ray t x) (by simpa using hx)).map Complex.reCLM.toAddMonoidHom Complex.continuous_re
  have h' := h.tendsto_sum_nat
  have h'' : Tendsto (fun n : ℕ => (harmonic n : ℝ) - ∑ k ∈ Finset.range n, kernel t (x + k))
      atTop (𝓝 ((digamma (ray t x)).re + Real.eulerMascheroniConstant)) := by
    convert h' using 2
    · simp only [Function.comp_apply, ← Finset.sum_sub_distrib, cast_harmonic]
      apply Finset.sum_congr rfl
      intro k _
      change _ = (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + ray t x)).re
      rw [sub_re, show (k : ℂ) + ray t x = ray t (x + k) by simp [ray]; ring, inv_re_ray]
      rw [show (k : ℂ) + 1 = ray 0 ((k : ℝ) + 1) by simp [ray], inv_re_ray]
      unfold kernel
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      have hk : 0 < (k : ℝ) + 1 := by positivity
      field_simp
    · simp
  convert h''.sub Real.tendsto_harmonic_sub_log using 2 <;> ring

/-- The shifted logarithm at the end of the midpoint sum has the same asymptotic
as `log n`. -/
private lemma tendsto_log_sub_half_log_sq (a t : ℝ) (ht0 : 0 < t) :
    Tendsto (fun n : ℕ => Real.log n - (1/2 : ℝ) * Real.log ((a + n) ^ 2 + t ^ 2))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => 1 + a / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (hn.const_div_atTop a).const_add 1
  have ht := hn.const_div_atTop t
  have hl : Tendsto (fun n : ℕ => (1 + a / (n : ℝ)) ^ 2 + (t / (n : ℝ)) ^ 2)
      atTop (𝓝 1) := by simpa using (ha.pow 2).add (ht.pow 2)
  have hh := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hl).const_mul (-1/2 : ℝ)
  simp only [Real.log_one, mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  dsimp only [Function.comp_apply]
  rw [show (1 + a / (n : ℝ)) ^ 2 + (t / (n : ℝ)) ^ 2 =
      ((a + n) ^ 2 + t ^ 2) / (n : ℝ) ^ 2 by field_simp; ring]
  have h : (a + (n : ℝ)) ^ 2 + t ^ 2 ≠ 0 := by positivity
  rw [Real.log_div h (pow_ne_zero _ hn0), Real.log_pow]
  push_cast
  ring

private def partialLower (x : ℝ) : ℝ :=
  (1/2 : ℝ) * Real.log ((x + 21/2) ^ 2 + height ^ 2) -
    ∑ k ∈ Finset.range 11, kernel height (x + k)

private lemma digamma_at_height_lower {x : ℝ} (hx : 1/2 ≤ x) :
    partialLower x ≤ (digamma (ray height x)).re := by
  let a : ℝ := x + 21/2
  have hx0 : 0 < x := by linarith
  have ht : 0 < height := by norm_num [height]
  have ha : (26/15) * height ≤ a := by dsimp [a]; unfold height; linarith
  have hg : Tendsto (fun n : ℕ => Real.log (↑(11 + n : ℕ)) -
      ∑ k ∈ Finset.range (11 + n), kernel height (x + k)) atTop (𝓝 (digamma (ray height x)).re) := by
    simpa only [Function.comp_def, add_comm 11] using
      (digamma_limit (t := height) hx0).comp (tendsto_add_atTop_nat 11)
  have hlower : Tendsto (fun n : ℕ => (Real.log n - (1/2 : ℝ) *
      Real.log ((a + n) ^ 2 + height ^ 2)) + partialLower x) atTop (𝓝 (partialLower x)) := by
    simpa only [zero_add] using (tendsto_log_sub_half_log_sq a height ht).add_const (partialLower x)
  apply le_of_tendsto_of_tendsto hlower hg
  filter_upwards with n
  dsimp only [partialLower]
  change _ ≤ Real.log (↑(11 + n : ℕ)) - ∑ k ∈ Finset.range (11 + n), kernel height (x + k)
  rw [Finset.sum_range_add, Nat.cast_add]
  have h := tail_bound ht ha n
  simp only [Nat.cast_ofNat] at h ⊢
  have hs : (∑ k ∈ Finset.range n, kernel height (a + 1/2 + ↑k)) =
      ∑ k ∈ Finset.range n, kernel height (x + (11 + ↑k)) := by
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    dsimp [a]
    ring
  rw [hs] at h
  have hl : Real.log (n : ℝ) ≤ Real.log ((11 : ℝ) + n) := by
    by_cases hn : n = 0
    · simp [hn, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11)]
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn)
      linarith
  simp only [a, Nat.cast_add, Nat.cast_ofNat] at h ⊢
  linarith

private lemma digamma_vertical_mono {x t : ℝ} (hx : 0 < x) (ht : height ≤ t) :
    (digamma (ray height x)).re ≤ (digamma (ray t x)).re := by
  apply le_of_tendsto_of_tendsto (digamma_limit hx) (digamma_limit hx)
  filter_upwards with n
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro k _
  have hk : 0 ≤ x + (k : ℝ) := by positivity
  have hh : 0 < height := by norm_num [height]
  have ht2 : height ^ 2 ≤ t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t + height by linarith)]
  exact div_le_div_of_nonneg_left hk (by positivity) (by linarith)

-- Integer polynomial arithmetic for the sign certificate below. The coefficients
-- are stored in ascending degree, and evaluated by Horner's rule.
private def coeffAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: coeffAdd xs ys

private def coeffMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => coeffAdd (ys.map (x * ·)) (0 :: coeffMul xs ys)

private noncomputable def coeffEval (u : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => c + u * coeffEval u cs

private lemma coeffEval_add (u : ℝ) (xs ys : List ℤ) :
    coeffEval u (coeffAdd xs ys) = coeffEval u xs + coeffEval u ys := by
  induction xs generalizing ys with
  | nil => simp [coeffAdd, coeffEval]
  | cons x xs ih =>
    cases ys with
    | nil => simp [coeffAdd, coeffEval]
    | cons y ys => simp [coeffAdd, coeffEval, ih]; ring

private lemma coeffEval_scale (u : ℝ) (c : ℤ) (xs : List ℤ) :
    coeffEval u (xs.map (c * ·)) = c * coeffEval u xs := by
  induction xs with
  | nil => simp [coeffEval]
  | cons x xs ih => simp [coeffEval, ih]; ring

private lemma coeffEval_mul (u : ℝ) (xs ys : List ℤ) :
    coeffEval u (coeffMul xs ys) = coeffEval u xs * coeffEval u ys := by
  induction xs with
  | nil => simp [coeffMul, coeffEval]
  | cons x xs ih =>
    rw [coeffMul, coeffEval_add, coeffEval_scale]
    simp only [coeffEval, Int.cast_zero, zero_add, ih]
    ring

private lemma coeffEval_nonneg {u : ℝ} (hu : 0 ≤ u) (cs : List ℤ)
    (hc : cs.all (fun c => 0 ≤ c) = true) : 0 ≤ coeffEval u cs := by
  induction cs with
  | nil => simp [coeffEval]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact add_nonneg (by exact_mod_cast hc.1) (mul_nonneg hu (ih hc.2))

/- The inequality `log (B / A) / 2 ≥ (B - A) / (B + A)` reduces the
   comparison with the endpoint to the sign of a rational function.
   Scale the variable by 100000 to make the linear and quadratic coefficients integral. -/
private def cbase (k : ℕ) : ℤ := 50000 + 100000 * (k : ℤ)
private def qcoeff (k : ℕ) : ℤ := cbase k ^ 2 + 629073 ^ 2
private def denCoeff (k : ℕ) : List ℤ :=
  [qcoeff k ^ 2, qcoeff k * (2 * cbase k), qcoeff k]
private def numCoeff (k : ℕ) : List ℤ := [100000 * (cbase k ^ 2 - 629073 ^ 2), 100000 * cbase k]
private def logDenCoeff : List ℤ := [2 * (1100000 ^ 2 + 629073 ^ 2), 2200000, 1]

/-- Numerator and denominator obtained by adding the indicated fractions. -/
private def addFractions : List ℕ → List ℤ × List ℤ
  | [] => ([], [1])
  | k :: ks =>
      let (n, d) := addFractions ks
      (coeffAdd (coeffMul (numCoeff k) d) (coeffMul n (denCoeff k)), coeffMul (denCoeff k) d)

private lemma eval_denCoeff (u : ℝ) (k : ℕ) :
    coeffEval u (denCoeff k) =
      (((cbase k : ℤ) : ℝ) ^ 2 + 629073 ^ 2) * (((cbase k : ℤ) : ℝ) + u) ^ 2 +
        (((cbase k : ℤ) : ℝ) ^ 2 + 629073 ^ 2) * 629073 ^ 2 := by
  simp [denCoeff, qcoeff, coeffEval]
  ring

private lemma eval_numCoeff (u : ℝ) (k : ℕ) :
    coeffEval u (numCoeff k) =
      100000 * (((cbase k : ℤ) : ℝ) * (((cbase k : ℤ) : ℝ) + u) - 629073 ^ 2) := by
  simp [numCoeff, coeffEval]
  ring

private lemma eval_addFractions (u : ℝ) (ks : List ℕ) :
    0 < coeffEval u (addFractions ks).2 ∧
      coeffEval u (addFractions ks).1 / coeffEval u (addFractions ks).2 =
        (ks.map (fun k => coeffEval u (numCoeff k) / coeffEval u (denCoeff k))).sum := by
  induction ks with
  | nil => norm_num [addFractions, coeffEval]
  | cons k ks ih =>
    have hd : 0 < coeffEval u (denCoeff k) := by rw [eval_denCoeff]; positivity
    simp only [addFractions, coeffEval_add, coeffEval_mul, List.map_cons, List.sum_cons]
    refine ⟨mul_pos hd ih.1, ?_⟩
    rw [← ih.2]
    field_simp [hd.ne', ih.1.ne']

private def lowerNumerator : List ℤ :=
  let (n, d) := addFractions (List.range 11)
  coeffAdd (coeffMul [2200000, 1] d) (coeffMul logDenCoeff n)

set_option maxRecDepth 4096 in
private lemma lowerNumerator_nonneg : lowerNumerator.all (fun c => 0 ≤ c) = true := by
  decide +kernel

private lemma rational_lower_check (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ (2200000 + u) / (2 * (1100000 ^ 2 + 629073 ^ 2) + 2200000 * u + u ^ 2) +
      ∑ k ∈ Finset.range 11, coeffEval u (numCoeff k) / coeffEval u (denCoeff k) := by
  have h := coeffEval_nonneg hu _ lowerNumerator_nonneg
  have hp := eval_addFractions u (List.range 11)
  have he : coeffEval u logDenCoeff = 2 * (1100000 ^ 2 + 629073 ^ 2) + 2200000 * u + u ^ 2 := by
    norm_num [logDenCoeff, coeffEval]
    ring
  have hlog : 0 < coeffEval u logDenCoeff := by rw [he]; positivity
  have he' : coeffEval u [2200000, 1] = 2200000 + u := by norm_num [coeffEval]
  have hsum : ((List.range 11).map (fun k => coeffEval u (numCoeff k) / coeffEval u (denCoeff k))).sum =
      ∑ k ∈ Finset.range 11, coeffEval u (numCoeff k) / coeffEval u (denCoeff k) := by
    simp only [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  rw [← he, ← he', ← hsum, ← hp.2]
  have hdiv := div_nonneg h (mul_nonneg hlog.le hp.1.le)
  simpa only [lowerNumerator, coeffEval_add, coeffEval_mul, add_div,
    mul_div_mul_right _ _ hp.1.ne', mul_div_mul_left _ _ hlog.ne'] using hdiv

private lemma partialLower_le {x : ℝ} (hx : 1/2 ≤ x) : partialLower (1/2) ≤ partialLower x := by
  let v : ℝ := x - 1/2
  have hv : 0 ≤ v := sub_nonneg.mpr hx
  let a : ℝ := 121 + height ^ 2
  let b : ℝ := (11 + v) ^ 2 + height ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hlog : (b - a) / (b + a) ≤ (1/2 : ℝ) * Real.log b - (1/2 : ℝ) * Real.log a := by
    have ha' : a ≤ b := by dsimp [a, b]; nlinarith [sq_nonneg v]
    let y := (b - a) / (b + a)
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ha') (by positivity)
    have hy1 : y < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have h := Real.sum_range_le_log_div hy hy1 1
    have hh : (1 + y) / (1 - y) = b / a := by
      dsimp [y]
      field_simp [ha.ne']
      ring
    rw [hh, Real.log_div hb.ne' ha.ne'] at h
    simp at h
    linarith
  have hrat := rational_lower_check (100000 * v) (by positivity)
  have hfirst : (2200000 + 100000 * v) /
        (2 * (1100000 ^ 2 + 629073 ^ 2) + 2200000 * (100000 * v) + (100000 * v) ^ 2) =
        (22 + v) / (100000 * (b + a)) := by
    have hba : b + a ≠ 0 := by positivity
    have hden : 2 * (1100000 ^ 2 + 629073 ^ 2) + 2200000 * (100000 * v) +
          (100000 * v) ^ 2 = (100000 : ℝ) ^ 2 * (b + a) := by
      dsimp [a, b, height]
      ring
    rw [hden]
    field_simp
    ring
  have hterm (k : ℕ) :
      v * 100000 * (coeffEval (100000 * v) (numCoeff k) / coeffEval (100000 * v) (denCoeff k)) =
        kernel height ((1/2 : ℝ) + k) - kernel height (x + k) := by
    rw [eval_numCoeff, eval_denCoeff]
    simp only [cbase, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, kernel]
    rw [show x = 1/2 + v by dsimp [v]; ring]
    have h₁ : 0 < ((1/2 : ℝ) + (k : ℝ)) ^ 2 + height ^ 2 := by
      unfold height
      positivity
    have h₂ : 0 < ((1/2 : ℝ) + v + (k : ℝ)) ^ 2 + height ^ 2 := by
      unfold height
      positivity
    rw [show (50000 + 100000 * (k : ℝ)) * (50000 + 100000 * k + 100000 * v) - 629073 ^ 2 =
        (100000 : ℝ) ^ 2 * (((1/2 : ℝ) + k) * (1/2 + v + k) - height ^ 2) by unfold height; ring]
    rw [show ((50000 + 100000 * (k : ℝ)) ^ 2 + 629073 ^ 2) * (50000 + 100000 * k + 100000 * v) ^ 2 +
          ((50000 + 100000 * (k : ℝ)) ^ 2 + 629073 ^ 2) * 629073 ^ 2 =
        (100000 : ℝ) ^ 4 * (((1/2 : ℝ) + k) ^ 2 + height ^ 2) *
          (((1/2 : ℝ) + v + k) ^ 2 + height ^ 2) by unfold height; ring]
    field_simp
    ring
  have hrat' := mul_nonneg (show 0 ≤ v * 100000 by positivity) hrat
  rw [mul_add, Finset.mul_sum, hfirst] at hrat'
  simp_rw [hterm] at hrat'
  rw [Finset.sum_sub_distrib] at hrat'
  have hfirst' : v * 100000 * ((22 + v) / (100000 * (b + a))) = (b - a) / (b + a) := by
    have hba : b + a ≠ 0 := by positivity
    field_simp
    dsimp [a, b]
    ring
  rw [hfirst'] at hrat'
  unfold partialLower
  rw [show ((1/2 : ℝ) + 21/2) ^ 2 + height ^ 2 = a by dsimp [a]; ring,
    show (x + 21/2) ^ 2 + height ^ 2 = b by dsimp [b, v]; ring]
  linarith

private lemma partialLower_endpoint :
    Real.log (2 * Real.pi) + 1/1000000 < partialLower (1/2) := by
  let a : ℝ := 121 + height ^ 2
  let b : ℝ := (2 * 3.141593) ^ 2
  have ha : 0 < a := by norm_num [a, height]
  have hb : 0 < b := by norm_num [b]
  let y := (a - b) / (a + b)
  have hy : 0 ≤ y := by norm_num [y, a, b, height]
  have hy1 : y < 1 := by norm_num [y, a, b, height]
  have hs := Real.sum_range_le_log_div hy hy1 9
  have he : (1 + y) / (1 - y) = a / b := by norm_num [y, a, b, height]
  rw [he, Real.log_div ha.ne' hb.ne'] at hs
  have hn : (∑ k ∈ Finset.range 11, kernel height ((1/2 : ℝ) + k)) + 1/1000000 <
      ∑ i ∈ Finset.range 9, y ^ (2 * i + 1) / (2 * ↑i + 1) := by
    norm_num [Finset.sum_range_succ, y, a, b, height, kernel]
  have hc := Real.log_lt_log (by positivity : 0 < 2 * Real.pi)
    (show 2 * Real.pi < (2 * 3.141593 : ℝ) by linarith [Real.pi_lt_d6])
  unfold partialLower
  rw [show ((1 / 2 : ℝ) + 21 / 2) ^ 2 + height ^ 2 = a by dsimp [a]; ring]
  rw [show Real.log b = 2 * Real.log (2 * 3.141593) by dsimp [b]; rw [Real.log_pow]; norm_num] at hs
  linarith

private lemma digamma_large {x t : ℝ} (hx : 1/2 ≤ x) (ht : height ≤ t) :
    Real.log (2 * Real.pi) + 1/1000000 < (digamma (ray t x)).re :=
  partialLower_endpoint.trans_le ((partialLower_le hx).trans
    ((digamma_at_height_lower hx).trans (digamma_vertical_mono (by linarith) ht)))

private lemma gamma_log_deriv {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log ‖Gamma (ray t y)‖) (digamma (ray t x)).re x := by
  have hdiff := Complex.differentiableAt_Gamma (ray t x) (fun n he => by
    have h := congrArg Complex.re he
    simp only [ray_re, neg_re, natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have hg := Gamma_ne_zero_of_re_pos (show 0 < (ray t x).re by simpa using hx)
  have hr : HasDerivAt (fun y : ℝ => Gamma (ray t y)) (deriv Gamma (ray t x)) x := by
    have hinner : HasDerivAt (fun z : ℂ => z + (t : ℂ) * I) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).add_const _
    simpa only [ray, mul_one, Function.comp_def] using (hdiff.hasDerivAt.comp (x : ℂ) hinner).comp_ofReal
  have hp : 0 < ‖Gamma (ray t x)‖ := norm_pos_iff.mpr hg
  have hs : HasDerivAt (fun y : ℝ => (1/2 : ℝ) * Real.log (‖Gamma (ray t y)‖ ^ 2))
      ((digamma (ray t x)).re) x := by
    have h := (hr.norm_sq.log (pow_ne_zero 2 hp.ne')).const_mul (1/2 : ℝ)
    convert h using 1 <;> try rfl
    rw [digamma_def, logDeriv_apply, Complex.inner, Complex.div_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm]
    ring
  have he : (fun y : ℝ => (1/2 : ℝ) * Real.log (‖Gamma (ray t y)‖ ^ 2)) =
      fun y : ℝ => Real.log ‖Gamma (ray t y)‖ := by
    funext y
    rw [Real.log_pow]
    norm_num
    ring
  rwa [he] at hs

private def reflectionFactor (z : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-z) * Gamma z * Complex.cos (Real.pi * z / 2)

private def cosineSquare (t x : ℝ) : ℝ := (Real.cosh (Real.pi * t) + Real.cos (Real.pi * x)) / 2

private lemma cosineSquare_eq (t x : ℝ) :
    ‖Complex.cos ((Real.pi : ℂ) * ray t x / 2)‖ ^ 2 = cosineSquare t x := by
  let a := Real.pi * x / 2
  let b := Real.pi * t / 2
  have he : (Real.pi : ℂ) * ray t x / 2 = (a : ℂ) + (b : ℂ) * I := by
    simp only [ray, a, b, ofReal_div, ofReal_mul, ofReal_ofNat]
    ring
  rw [he, Complex.cos_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  unfold cosineSquare
  rw [show Real.pi * x = 2 * a by dsimp [a]; ring, show Real.pi * t = 2 * b by dsimp [b]; ring,
    Real.cosh_two_mul, Real.cos_two_mul']
  have h₁ := Real.sin_sq_add_cos_sq a
  have h₂ := Real.cosh_sq_sub_sinh_sq b
  nlinarith [congrArg (fun r : ℝ => r * Real.sin a ^ 2) h₂,
    congrArg (fun r : ℝ => r * Real.cosh b ^ 2) h₁]

private lemma large_cosh {t : ℝ} (ht : height ≤ t) : 2500000 < Real.cosh (Real.pi * t) := by
  have ht' : (6 : ℝ) < t := by unfold height at ht; linarith
  have ha : (18 : ℝ) ≤ Real.pi * t := by
    nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) (sub_pos.mpr ht')]
  have h := (Real.pow_div_factorial_le_exp 18 (by norm_num) 17).trans (Real.exp_le_exp.mpr ha)
  norm_num [Nat.factorial] at h
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(Real.pi * t))]

private lemma cosineSquare_pos {t x : ℝ} (ht : height ≤ t) : 0 < cosineSquare t x := by
  unfold cosineSquare
  linarith [large_cosh ht, Real.neg_one_le_cos (Real.pi * x)]

private lemma log_cosineSquare_deriv {t x : ℝ} (ht : height ≤ t) :
    HasDerivAt (fun y => (1/2 : ℝ) * Real.log (cosineSquare t y))
      ((-Real.pi * Real.sin (Real.pi * x)) / (2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * x)))) x := by
  have ha : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h := (ha.cos.const_add (Real.cosh (Real.pi * t))).div_const 2
  have hp := cosineSquare_pos (x := x) ht
  have hd : HasDerivAt (cosineSquare t) (-Real.pi * Real.sin (Real.pi * x) / 2) x := by
    convert h using 1 <;> try rfl
    ring
  convert (hd.log hp.ne').const_mul (1/2 : ℝ) using 1 <;> try rfl
  unfold cosineSquare at hp ⊢
  have : Real.cosh (Real.pi * t) + Real.cos (Real.pi * x) ≠ 0 := by linarith
  field_simp

private lemma cos_contribution_lower {t x : ℝ} (ht : height ≤ t) :
    -(1/1000000 : ℝ) ≤
      (-Real.pi * Real.sin (Real.pi * x)) / (2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * x))) := by
  have hp := cosineSquare_pos (x := x) ht
  unfold cosineSquare at hp
  rw [le_div_iff₀ (by linarith : 0 < 2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * x)))]
  have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.pi * x)) Real.pi_pos.le
  linarith [large_cosh ht, Real.neg_one_le_cos (Real.pi * x), Real.pi_lt_four]

private def logFactor (t x : ℝ) : ℝ :=
  Real.log 2 - x * Real.log (2 * Real.pi) + Real.log ‖Gamma (ray t x)‖ +
    (1/2 : ℝ) * Real.log (cosineSquare t x)

private lemma logFactor_eq {t x : ℝ} (hx : 0 < x) (ht : height ≤ t) :
    logFactor t x = Real.log ‖reflectionFactor (ray t x)‖ := by
  have hg := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (show 0 < (ray t x).re by simpa using hx))
  have hp := cosineSquare_pos (x := x) ht
  have hc : ‖Complex.cos ((Real.pi : ℂ) * ray t x / 2)‖ ≠ 0 := by
    intro he
    rw [← cosineSquare_eq, he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hp
    exact (lt_irrefl _) hp
  unfold reflectionFactor logFactor
  rw [norm_mul, norm_mul, norm_mul, ← ofReal_ofNat (n := 2), ← ofReal_mul,
    norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [neg_re, ray_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  change _ = Real.log (2 * (2 * Real.pi) ^ (-x) * ‖Gamma (ray t x)‖ *
    ‖Complex.cos ((Real.pi : ℂ) * ray t x / 2)‖)
  have hr := Real.rpow_pos_of_pos (x := 2 * Real.pi) (by positivity) (-x)
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') hg.ne') hc,
    Real.log_mul (mul_ne_zero two_ne_zero hr.ne') hg.ne', Real.log_mul two_ne_zero hr.ne',
    Real.log_rpow (by positivity), ← cosineSquare_eq, Real.log_pow]
  push_cast
  ring

private lemma logFactor_half {t : ℝ} (ht : height ≤ t) : logFactor t (1/2) = 0 := by
  let s := ray t (1/2)
  let c := Real.cosh (Real.pi * t)
  have hc : 0 < c := by have := large_cosh ht; dsimp [c]; linarith
  have hconj : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext <;> norm_num [s]
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = (c : ℂ) := by
    rw [show (Real.pi : ℂ) * s = (Real.pi : ℂ)/2 + ((Real.pi * t : ℝ) : ℂ) * I by
      simp only [s, ray, ofReal_div, ofReal_one, ofReal_ofNat, ofReal_mul]; ring,
      Complex.sin_add_mul_I, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
    simp [c]
  have hgamma := congrArg norm (Gamma_mul_Gamma_one_sub s)
  rw [hconj, Gamma_conj, hsin, norm_mul, norm_conj, norm_div, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_of_nonneg hc.le, ← pow_two] at hgamma
  have hlog := congrArg Real.log hgamma
  rw [Real.log_pow, Real.log_div Real.pi_pos.ne' hc.ne'] at hlog
  have hcos : cosineSquare t (1/2) = c / 2 := by
    unfold cosineSquare c
    rw [show Real.pi * (1/2) = Real.pi / 2 by ring, Real.cos_pi_div_two, add_zero]
  rw [logFactor, hcos, Real.log_div hc.ne' two_ne_zero,
    Real.log_mul two_ne_zero Real.pi_pos.ne']
  change (2 : ℝ) * Real.log ‖Gamma s‖ = _ at hlog
  change Real.log 2 - (1/2 : ℝ) * (Real.log 2 + Real.log Real.pi) + Real.log ‖Gamma s‖ +
    (1/2 : ℝ) * (Real.log c - Real.log 2) = 0
  linarith

private lemma factor_large {x t : ℝ} (hx : 1/2 < x) (ht : height ≤ t) :
    1 < ‖reflectionFactor (ray t x)‖ := by
  have hd {y : ℝ} (hy : 1/2 ≤ y) : HasDerivAt (logFactor t)
      (-(Real.log (2 * Real.pi)) + (digamma (ray t y)).re +
      (-Real.pi * Real.sin (Real.pi * y)) / (2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * y)))) y := by
    have hlin := ((hasDerivAt_id y).mul_const (Real.log (2 * Real.pi))).const_sub (Real.log 2)
    unfold logFactor
    simpa [Pi.add_def, neg_mul] using
      (hlin.add (gamma_log_deriv (t := t) (by linarith))).add (log_cosineSquare_deriv ht)
  have hm : StrictMonoOn (logFactor t) (Ici (1/2 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun _ h => (hd h).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 1/2 ≤ y := interior_subset hy
      rw [(hd hy').deriv]
      linarith [digamma_large hy' ht, cos_contribution_lower (x := y) ht]
  have hpos := hm (show (1/2 : ℝ) ∈ Ici (1/2 : ℝ) by exact Set.mem_Ici.mpr le_rfl) (show x ∈ Ici (1/2 : ℝ) from hx.le) hx
  rw [logFactor_half ht, logFactor_eq (by linarith) ht] at hpos
  exact (Real.log_pos_iff (norm_nonneg _)).mp hpos

end
end SpiraProof

open SpiraProof in
theorem solution :
    ∀ s : ℂ, 1/2 < s.re → (6.29073 : ℝ) ≤ s.im → ‖riemannZeta s‖ < ‖riemannZeta (1 - s)‖ := by
  intro s hs ht
  have ht0 : 0 < s.im := by linarith
  have hn (n : ℕ) : s ≠ -(n : ℂ) := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hζ : riemannZeta s ≠ 0 := by
    intro hz
    have htriv : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
      rintro ⟨n, hn⟩
      have hi := congrArg Complex.im hn
      simp [Complex.mul_im] at hi
      linarith
    exact hs.ne' (mathlib_riemannHypothesis s hz htriv hs1)
  have hf := factor_large hs (t := s.im) ht
  rw [show ray s.im s.re = s by exact Complex.re_add_im s] at hf
  rw [riemannZeta_one_sub hn hs1, ← reflectionFactor, norm_mul]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hζ) hf
