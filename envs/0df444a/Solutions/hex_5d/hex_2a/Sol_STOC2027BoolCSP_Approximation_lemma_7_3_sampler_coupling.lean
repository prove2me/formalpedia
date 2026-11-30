-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_3_sampler_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:19:09.403674+00:00
-- url     : https://prove2.me/submissions/6bb98c35-b2ef-423d-9f91-5841fcea4ad4

import Mathlib
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine

section L73Aux
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Interval

namespace L73

/-- standard normal cdf -/
noncomputable abbrev Phi : ℝ → ℝ := fun x => cdf (gaussianReal 0 1) x

lemma Phi_eq (x : ℝ) : Phi x = WeakSimplex.normalCDF x := by
  show cdf (gaussianReal 0 1) x = _
  rw [cdf_eq_real, measureReal_def, ← WeakSimplex.normalCDF_eq_measure_Iic,
    ENNReal.toReal_ofReal (WeakSimplex.normalCDF_pos x).le]

lemma normalPDF_eq (x : ℝ) : WeakSimplex.normalPDF x = (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := by
  simp [WeakSimplex.normalPDF, gaussianPDFReal]

lemma normalPDF_le (x : ℝ) : WeakSimplex.normalPDF x ≤ 1 / 2 := by
  rw [normalPDF_eq]
  have h1 : exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith [sq_nonneg x]
  have h2 : (2 : ℝ) ≤ √(2 * π) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [pi_gt_three])
  have h3 : (√(2 * π))⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  calc (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) ≤ (1/2) * 1 :=
        mul_le_mul h3 h1 (exp_pos _).le (by norm_num)
    _ = 1/2 := by ring

lemma continuous_Phi : Continuous Phi := by
  have : Phi = WeakSimplex.normalCDF := funext Phi_eq
  rw [this, continuous_iff_continuousAt]
  exact fun x => (WeakSimplex.hasDerivAt_normalCDF x).continuousAt

lemma strictMono_Phi : StrictMono Phi := by
  have : Phi = WeakSimplex.normalCDF := funext Phi_eq
  rw [this]
  exact strictMono_of_hasDerivAt_pos WeakSimplex.hasDerivAt_normalCDF WeakSimplex.normalPDF_pos

lemma Phi_pos (x : ℝ) : 0 < Phi x := by rw [Phi_eq]; exact WeakSimplex.normalCDF_pos x
lemma Phi_lt_one (x : ℝ) : Phi x < 1 := by rw [Phi_eq]; exact WeakSimplex.normalCDF_lt_one x

/-- Lipschitz bound: `Φ y − Φ x ≤ (y − x)/2` for `x ≤ y`. -/
lemma Phi_sub_le {x y : ℝ} (hxy : x ≤ y) : Phi y - Phi x ≤ (y - x) / 2 := by
  have h : Phi = WeakSimplex.normalCDF := funext Phi_eq
  rw [h]
  have := image_sub_le_mul_sub_of_deriv_le (f := WeakSimplex.normalCDF)
    (fun z => (WeakSimplex.hasDerivAt_normalCDF z).differentiableAt) (C := 1/2)
    (fun z => by rw [(WeakSimplex.hasDerivAt_normalCDF z).deriv]; exact normalPDF_le z) hxy
  linarith

lemma Phi_neg (t : ℝ) : Phi (-t) = 1 - Phi t := by
  have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hA : (gaussianReal 0 1) (Iic (-t)) = (gaussianReal 0 1) (Ici t) := by
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  show cdf (gaussianReal 0 1) (-t) = 1 - cdf (gaussianReal 0 1) t
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, hA, ← Ioi_ae_eq_Ici.measure_eq (μ := gaussianReal 0 1)]
  rw [← compl_Iic, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic]

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0; rw [neg_zero] at this; linarith

/-- Gaussian tail: for `t ≥ 1`, `Φ(-t) ≤ exp(-t²/2)`. -/
lemma Phi_neg_le_exp {t : ℝ} (ht : 1 ≤ t) : Phi (-t) ≤ exp (-(t ^ 2) / 2) := by
  rw [Phi_eq]
  have hm := WeakSimplex.mills_upper t (by linarith)
  have h1 : WeakSimplex.normalPDF t / t ≤ WeakSimplex.normalPDF t :=
    div_le_self (WeakSimplex.normalPDF_pos t).le ht
  have h2 : WeakSimplex.normalPDF t ≤ exp (-(t ^ 2) / 2) := by
    rw [normalPDF_eq]
    have h3 : (√(2 * π))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (sqrt_pos.2 (by positivity))]
      rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt (by linarith [pi_gt_three])
    calc (√(2 * π))⁻¹ * exp (-(t ^ 2) / 2) ≤ 1 * exp (-(t ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h3 (exp_pos _).le
      _ = _ := one_mul _
  linarith

/-- `exp(-y) ≤ 2^{-n}` when `y ≥ n`. -/
lemma exp_neg_le_two_pow {y : ℝ} {n : ℕ} (h : (n : ℝ) ≤ y) : exp (-y) ≤ (2 : ℝ)⁻¹ ^ n := by
  have hl : log 2 < 1 := by have := log_two_lt_d9; linarith
  have hl0 : 0 < log 2 := log_pos (by norm_num)
  calc exp (-y) ≤ exp (-(n * log 2)) := by
        apply exp_le_exp.2
        nlinarith [hl, hl0, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    _ = (2 : ℝ)⁻¹ ^ n := by
        rw [exp_neg, exp_nat_mul, exp_log (by norm_num), inv_pow]


open STOC2027BoolCSP.Approximation.Sampler

lemma rexp_bound {y : ℝ} {n : ℕ} (hx : |y| / n.succ ≤ 1 / 2) :
    |exp y - ∑ m ∈ Finset.range n, y ^ m / m.factorial| ≤ |y| ^ n / n.factorial * 2 := by
  have hxc : ‖(y : ℂ)‖ / n.succ ≤ 1 / 2 := by simpa [Complex.norm_real] using hx
  have := Complex.exp_bound' hxc
  have e : (Complex.exp (y:ℂ) - ∑ m ∈ Finset.range n, (y:ℂ) ^ m / m.factorial) =
      ((exp y - ∑ m ∈ Finset.range n, y ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]; rfl
  rw [e, Complex.norm_real, Complex.norm_real] at this
  simpa using this

lemma fact_bound (C : ℕ) : ∀ n, 2 * C ≤ n → C ^ n * 2 ^ n ≤ C ^ (2 * C) * 2 ^ (2 * C) * n.factorial := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    calc C ^ (n + 1) * 2 ^ (n + 1) = (C ^ n * 2 ^ n) * (2 * C) := by ring
      _ ≤ (C ^ (2 * C) * 2 ^ (2 * C) * n.factorial) * (n + 1) :=
          Nat.mul_le_mul ih (by omega)
      _ = C ^ (2 * C) * 2 ^ (2 * C) * ((n + 1) * n.factorial) := by ring

lemma eps_nat (b T : ℕ) :
    2 * T * (T * T) ^ (2 * (T * T) * (T * T) + 2 * (T * T) + T + b + 5) * 2 ^ (b + 5) ≤
      2 ^ (2 * (T * T) * (T * T) + 2 * (T * T) + T + b + 5) *
        (2 * (T * T) * (T * T) + 2 * (T * T) + T + b + 5).factorial := by
  set C := T * T with hC
  set m := 2 * C * C + 2 * C + T + b + 5 with hm
  have h1 := fact_bound C m (by nlinarith)
  have hT : T ≤ 2 ^ T := (Nat.lt_two_pow_self).le
  have hCC : C ^ (2 * C) ≤ 2 ^ (2 * C * C) := by
    calc C ^ (2 * C) ≤ (2 ^ C) ^ (2 * C) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (2 * C * C) := by rw [← pow_mul]; ring_nf
  have key : 2 * T * 2 ^ (b + 5) * (C ^ (2 * C) * 2 ^ (2 * C)) ≤ 2 ^ m * 2 ^ m := by
    calc 2 * T * 2 ^ (b + 5) * (C ^ (2 * C) * 2 ^ (2 * C))
        ≤ 2 * 2 ^ T * 2 ^ (b + 5) * (2 ^ (2 * C * C) * 2 ^ (2 * C)) := by gcongr
      _ = 2 ^ (1 + T + (b + 5) + 2 * C * C + 2 * C) := by rw [pow_add, pow_add, pow_add, pow_add]; ring
      _ ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ m * 2 ^ m := by rw [pow_add]
  have hpos : 0 < 2 ^ m := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 2 ^ m * (2 * T * C ^ m * 2 ^ (b + 5)) = 2 * T * 2 ^ (b + 5) * (C ^ m * 2 ^ m) := by ring
    _ ≤ 2 * T * 2 ^ (b + 5) * (C ^ (2 * C) * 2 ^ (2 * C) * m.factorial) := by gcongr
    _ = (2 * T * 2 ^ (b + 5) * (C ^ (2 * C) * 2 ^ (2 * C))) * m.factorial := by ring
    _ ≤ (2 ^ m * 2 ^ m) * m.factorial := by gcongr
    _ = 2 ^ m * (2 ^ m * m.factorial) := by ring

/-- `S(x) = ∫₀ˣ e^{-t²/2} dt`. -/
noncomputable def Sg (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, exp (-(t ^ 2) / 2)

lemma continuous_normalPDF : Continuous WeakSimplex.normalPDF := by
  have : WeakSimplex.normalPDF = fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := funext normalPDF_eq
  rw [this]; fun_prop

lemma Phi_eq_S (x : ℝ) : Phi x = 1 / 2 + (√(2 * π))⁻¹ * Sg x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := WeakSimplex.normalCDF) (f' := WeakSimplex.normalPDF)
    (fun t _ => WeakSimplex.hasDerivAt_normalCDF t)
    (continuous_normalPDF.intervalIntegrable _ _)
  have h2 : (∫ t in (0:ℝ)..x, WeakSimplex.normalPDF t) = (√(2 * π))⁻¹ * Sg x := by
    simp_rw [normalPDF_eq]; rw [intervalIntegral.integral_const_mul]; rfl
  rw [Phi_eq, ← Phi_eq 0, Phi_zero] at *
  linarith

lemma taylor_eq (L : ℕ) (x : ℚ) : ((taylorS L x : ℚ) : ℝ) =
    ∫ t in (0:ℝ)..(x:ℝ), ∑ j ∈ Finset.range (L + 1), (-(t ^ 2) / 2) ^ j / (j.factorial : ℝ) := by
  have hfun : ∀ j : ℕ, (fun t : ℝ => (-(t ^ 2) / 2) ^ j / (j.factorial : ℝ)) =
      fun t => ((-1) ^ j / (2 ^ j * (j.factorial : ℝ))) * t ^ (2 * j) := by
    intro j; funext t; rw [div_pow, neg_pow, pow_mul]; ring
  rw [intervalIntegral.integral_finset_sum (fun j _ => by
    rw [hfun j]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [taylorS]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hfun j, intervalIntegral.integral_const_mul, integral_pow]
  have : (2 * (j:ℝ) + 1) ≠ 0 := by positivity
  field_simp
  push_cast; ring

lemma S_err (b : ℕ) (x : ℚ) (hx : |(x : ℝ)| ≤ radius b) :
    |Sg x - taylorS (terms b) x| ≤ ((2 : ℝ) ^ (b + 5))⁻¹ := by
  set T := radius b with hTdef
  set m := terms b + 1 with hm
  have hmdef : m = 2 * (T * T) * (T * T) + 2 * (T * T) + T + b + 5 := by
    simp only [hm, terms, hTdef]
  rw [taylor_eq, Sg, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ => exp (-(t ^ 2) / 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ =>
      ∑ j ∈ Finset.range (terms b + 1), (-(t ^ 2) / 2) ^ j / (j.factorial : ℝ)).intervalIntegrable _ _)]
  set M : ℝ := ((T:ℝ) ^ 2 / 2) ^ m / m.factorial * 2 with hM
  have hbd : ∀ t ∈ Ι (0:ℝ) x, ‖exp (-(t ^ 2) / 2) -
      ∑ j ∈ Finset.range (terms b + 1), (-(t ^ 2) / 2) ^ j / (j.factorial : ℝ)‖ ≤ M := by
    intro t ht
    have htx : |t| ≤ |(x:ℝ)| := by
      rw [Set.uIoc, Set.mem_Ioc] at ht
      rcases le_total 0 (x:ℝ) with h | h
      · rw [min_eq_left h, max_eq_right h] at ht
        rw [abs_of_pos ht.1, abs_of_nonneg h]; exact ht.2
      · rw [min_eq_right h, max_eq_left h] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h]; linarith [ht.1]
    have htT : t ^ 2 ≤ (T:ℝ) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) (htx.trans hx) 2
    have hy : |(-(t ^ 2) / 2)| = t ^ 2 / 2 := by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t)]; norm_num
    have hmT : (T:ℝ) ^ 2 ≤ m := by
      have : T * T ≤ m := by rw [hmdef]; nlinarith
      exact_mod_cast (by nlinarith : T ^ 2 ≤ m)
    have := rexp_bound (y := -(t ^ 2) / 2) (n := m) (by
      rw [hy, div_le_iff₀ (by positivity)]; push_cast; nlinarith)
    rw [Real.norm_eq_abs]
    refine this.trans ?_
    rw [hy, hM]
    gcongr
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at h1
  refine h1.trans ?_
  have hn := eps_nat b T
  rw [← hmdef] at hn
  have hn' : (2 * T * (T * T) ^ m * 2 ^ (b + 5) : ℝ) ≤ 2 ^ m * m.factorial := by exact_mod_cast hn
  have hfp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc M * |(x:ℝ)| ≤ M * T := by gcongr
    _ = (2 * T * (T * T) ^ m) / (2 ^ m * m.factorial) := by
        rw [hM, div_pow, ← pow_two]; field_simp
    _ ≤ ((2 : ℝ) ^ (b + 5))⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith


lemma radius_sq (b : ℕ) : 4 * (b + 2) ≤ radius b * radius b := by
  have := Nat.lt_succ_sqrt (b + 1)
  simp only [radius]; nlinarith

lemma radius_pos (b : ℕ) : 2 ≤ radius b := by simp only [radius]; omega

lemma add_two_le_two_pow (b : ℕ) (hb : 2 ≤ b) : b + 2 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma radius_le (b : ℕ) (hb : 2 ≤ b) : radius b ≤ 2 ^ (b + 1) := by
  have h2 := add_two_le_two_pow b hb
  have h1 := Nat.sqrt_le_self (b + 1)
  simp only [radius]; rw [pow_succ]; omega

lemma tail_le (b : ℕ) (hb : 2 ≤ b) : Phi (-(radius b : ℝ)) ≤ ((2 : ℝ) ^ (b + 5))⁻¹ := by
  have hT : (1 : ℝ) ≤ radius b := by exact_mod_cast (by have := radius_pos b; omega : 1 ≤ radius b)
  refine (Phi_neg_le_exp hT).trans ?_
  rw [← inv_pow, show -((radius b : ℝ) ^ 2) / 2 = -((radius b : ℝ) ^ 2 / 2) by ring]
  apply exp_neg_le_two_pow
  have := radius_sq b
  have h : (4 * (b + 2) : ℝ) ≤ radius b * radius b := by exact_mod_cast this
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  push_cast; nlinarith

lemma test_sem (b J : ℕ) (hb : 2 ≤ b) (hJ : J < 2 ^ b) (x : ℚ) (hx : |(x : ℝ)| ≤ radius b) :
    (test b J x = true → ((J : ℝ) + 1 / 2) / 2 ^ b - 2 * ((2 : ℝ) ^ (b + 5))⁻¹ ≤ Phi x) ∧
    (test b J x = false → Phi x < ((J : ℝ) + 1 / 2) / 2 ^ b + 2 * ((2 : ℝ) ^ (b + 5))⁻¹) := by
  set T := radius b
  set ε : ℝ := ((2 : ℝ) ^ (b + 5))⁻¹
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = (√(2 * π))⁻¹ := ⟨_, rfl⟩
  set q : ℚ := (2 * (J : ℚ) + 1) / 2 ^ b - 1 with hq
  have hn : (0 : ℝ) < 2 ^ b := by positivity
  have hJr : (J : ℝ) + 1 ≤ 2 ^ b := by exact_mod_cast hJ
  have hqr : ((q : ℚ) : ℝ) = (2 * (J : ℝ) + 1) / 2 ^ b - 1 := by rw [hq]; push_cast; ring
  have hq1 : |((q : ℚ) : ℝ)| ≤ 1 := by
    rw [hqr, abs_le]; constructor
    · have : 0 ≤ (2 * (J : ℝ) + 1) / 2 ^ b := by positivity
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn]; linarith
  have hk0 : 0 < k := hkdef ▸ inv_pos.2 (sqrt_pos.2 (by positivity))
  have hk : k ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ √(2 * π) :=
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [pi_gt_three])
    rw [hkdef, inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  have e1 := S_err b x hx
  have hTT : |((T : ℚ) : ℝ)| ≤ T := by push_cast; rw [abs_of_nonneg (by positivity)]
  have e2 := S_err b (T : ℚ) hTT
  have hTc : ((T : ℚ) : ℝ) = (T : ℝ) := by push_cast; rfl
  rw [hTc] at e2
  have hτ := tail_le b hb
  have hτ0 : 0 ≤ Phi (-(T : ℝ)) := (Phi_pos _).le
  have hPT : Phi (T : ℝ) = 1 - Phi (-(T : ℝ)) := by rw [Phi_neg]; ring
  have hx' := Phi_eq_S (x : ℝ)
  have hT' := Phi_eq_S (T : ℝ)
  rw [← hkdef] at hx' hT'
  -- key identity
  have key : Phi x - ((J : ℝ) + 1 / 2) / 2 ^ b =
      k * ((Sg x - (q : ℝ) * Sg (T : ℝ))) - (q : ℝ) * Phi (-(T : ℝ)) := by
    have hp : ((J:ℝ) + 1 / 2) / 2 ^ b = ((q:ℝ) + 1) / 2 := by rw [hqr]; field_simp; ring
    rw [hx', hp]
    have : k * Sg (T : ℝ) = 1 / 2 - Phi (-(T : ℝ)) := by linarith
    linear_combination (q:ℝ) * this
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (taylorS (terms b) x : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (taylorS (terms b) (T : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hA] at e1
  rw [← hB] at e2
  have hsplit : Sg x - (q : ℝ) * Sg (T : ℝ) =
      (A - (q : ℝ) * B) + (Sg x - A) - (q : ℝ) * (Sg (T : ℝ) - B) := by ring
  have hqe : |(q : ℝ) * (Sg (T : ℝ) - B)| ≤ ε := by
    rw [abs_mul]; calc |(q:ℝ)| * |Sg (T : ℝ) - B| ≤ 1 * ε := by gcongr
      _ = ε := one_mul _
  have hqτ : |(q : ℝ) * Phi (-(T : ℝ))| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hτ0]; calc |(q:ℝ)| * Phi (-(T : ℝ)) ≤ 1 * ε := by gcongr
      _ = ε := one_mul _
  have hε0 : 0 ≤ ε := by positivity
  constructor
  · intro ht
    have hle : q * taylorS (terms b) (T : ℚ) ≤ taylorS (terms b) x := by
      simpa [test, hq] using ht
    have hle' : (q : ℝ) * B ≤ A := by rw [hA, hB]; exact_mod_cast hle
    have h3 : -(2 * ε) ≤ Sg x - (q : ℝ) * Sg (T : ℝ) := by
      rw [hsplit]; linarith [(abs_le.1 e1).1, (abs_le.1 hqe).2]
    have h5 : k * (-(2 * ε)) ≤ k * (Sg x - (q : ℝ) * Sg (T : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 hk0.le
    have h4 : k * (2 * ε) ≤ (1 / 2) * (2 * ε) := mul_le_mul_of_nonneg_right hk (by positivity)
    linarith [(abs_le.1 hqτ).2]
  · intro ht
    have hle : ¬ (q * taylorS (terms b) (T : ℚ) ≤ taylorS (terms b) x) := by
      simpa [test, hq] using ht
    have hle' : A < (q : ℝ) * B := by rw [hA, hB]; exact_mod_cast (not_le.1 hle)
    have h3 : Sg x - (q : ℝ) * Sg (T : ℝ) < 2 * ε := by
      rw [hsplit]; linarith [(abs_le.1 e1).2, (abs_le.1 hqe).1]
    have h5 : k * (Sg x - (q : ℝ) * Sg (T : ℝ)) < k * (2 * ε) := mul_lt_mul_of_pos_left h3 hk0
    have h4 : k * (2 * ε) ≤ (1 / 2) * (2 * ε) := mul_le_mul_of_nonneg_right hk (by positivity)
    linarith [(abs_le.1 hqτ).1]

lemma bisect_inv (b J : ℕ) (k : ℕ) :
    (bisect b J k).2 - (bisect b J k).1 = 2 * (radius b : ℚ) / 2 ^ k ∧
    -(radius b : ℚ) ≤ (bisect b J k).1 ∧ (bisect b J k).2 ≤ radius b ∧
    ((bisect b J k).1 = -(radius b : ℚ) ∨ test b J (bisect b J k).1 = false) ∧
    ((bisect b J k).2 = (radius b : ℚ) ∨ test b J (bisect b J k).2 = true) := by
  induction k with
  | zero => simp [bisect]; ring
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hw : 0 ≤ 2 * (radius b : ℚ) / 2 ^ k := by positivity
    rw [bisect]
    split_ifs with ht
    · refine ⟨?_, h2, by linarith, h4, Or.inr ht⟩
      rw [show ((bisect b J k).1 + (bisect b J k).2) / 2 - (bisect b J k).1 =
        ((bisect b J k).2 - (bisect b J k).1) / 2 by ring, h1, pow_succ]; field_simp
    · refine ⟨?_, by linarith, h3, Or.inr (by simpa using ht), h5⟩
      rw [show (bisect b J k).2 - ((bisect b J k).1 + (bisect b J k).2) / 2 =
        ((bisect b J k).2 - (bisect b J k).1) / 2 by ring, h1, pow_succ]; field_simp

theorem bracket (b : ℕ) (hb : 2 ≤ b) (J : ℕ) :
    |((sampleJ b J : ℚ) : ℝ)| ≤ radius b ∧
    (1 ≤ J → J + 2 ≤ 2 ^ b →
      (J : ℝ) / 2 ^ b ≤ Phi (sampleJ b J) ∧ Phi (sampleJ b J) ≤ ((J : ℝ) + 1) / 2 ^ b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bisect_inv b J (steps b)
  set lo := (bisect b J (steps b)).1
  set hi := (bisect b J (steps b)).2
  have hsJ : sampleJ b J = hi := rfl
  rw [hsJ]
  set T := radius b
  have hT2 : 2 ≤ T := radius_pos b
  have hw0 : 0 < 2 * (T : ℚ) / 2 ^ steps b := by
    have : (0:ℚ) < T := by exact_mod_cast (by omega : 0 < T)
    positivity
  have hwlt : 2 * (T : ℚ) / 2 ^ steps b < 2 * T := by
    rw [div_lt_iff₀ (by positivity)]
    have : (2:ℚ) ≤ 2 ^ steps b := by
      have : (2:ℚ) ^ 1 ≤ 2 ^ steps b := pow_le_pow_right₀ (by norm_num) (by simp [steps])
      simpa using this
    have : (0:ℚ) < T := by exact_mod_cast (by omega : 0 < T)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : -(T:ℚ) ≤ hi ∧ hi ≤ T := ⟨by linarith, h3⟩
    rw [abs_le]; constructor <;> [exact_mod_cast this.1; exact_mod_cast this.2]
  intro hJ1 hJ2
  -- real quantities
  set h : ℝ := ((2 : ℝ) ^ b)⁻¹ with hh
  have hn : (0 : ℝ) < 2 ^ b := by positivity
  have hh0 : 0 < h := by positivity
  set ε : ℝ := ((2 : ℝ) ^ (b + 5))⁻¹
  have hε : ε = h / 32 := by
    simp only [ε, hh, pow_add]; norm_num; ring
  have hJlt : J < 2 ^ b := by omega
  have hJr1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJr2 : ((J : ℝ) + 2) * h ≤ 1 := by
    have : (J : ℝ) + 2 ≤ 2 ^ b := by exact_mod_cast hJ2
    rw [hh, ← div_eq_mul_inv, div_le_one hn]; exact this
  have hp : ((J : ℝ) + 1 / 2) / 2 ^ b = (J + 1 / 2) * h := by rw [hh, div_eq_mul_inv]
  have hJh : (J : ℝ) / 2 ^ b = J * h := by rw [hh, div_eq_mul_inv]
  have hJ1h : ((J : ℝ) + 1) / 2 ^ b = (J + 1) * h := by rw [hh, div_eq_mul_inv]
  rw [hJh, hJ1h]
  have hJh1 : h ≤ J * h := by nlinarith
  -- width bound
  have hwr : ((2 * (T : ℚ) / 2 ^ steps b : ℚ) : ℝ) / 2 ≤ h / 4 := by
    have hTle : (T : ℝ) ≤ 2 ^ (b + 1) := by exact_mod_cast radius_le b hb
    push_cast
    simp only [steps, hh]
    rw [div_div, div_le_iff₀ (by positivity)]
    have : (2:ℝ) ^ (2 * b + 3) = 2 ^ b * 2 ^ (b + 1) * 4 := by
      rw [← pow_add, show 2 * b + 3 = b + (b + 1) + 2 by ring, pow_add]; norm_num
    rw [this]; field_simp; nlinarith
  have hdiff : ((hi : ℚ) : ℝ) - (lo : ℝ) = ((2 * (T : ℚ) / 2 ^ steps b : ℚ) : ℝ) := by
    rw [← h1]; push_cast; ring
  have hlohi : (lo : ℝ) ≤ hi := by
    have : lo ≤ hi := by linarith
    exact_mod_cast this
  have hLip := Phi_sub_le hlohi
  have hτ := tail_le b hb
  have hτ0 : 0 ≤ Phi (-(T : ℝ)) := (Phi_pos _).le
  have hPT : Phi (T : ℝ) = 1 - Phi (-(T : ℝ)) := by rw [Phi_neg]; ring
  have hloR : |((lo : ℚ) : ℝ)| ≤ T := by
    rw [abs_le]; constructor
    · exact_mod_cast h2
    · have : lo ≤ T := by linarith
      exact_mod_cast this
  have hhiR : |((hi : ℚ) : ℝ)| ≤ T := by
    rw [abs_le]; constructor
    · have : -(T:ℚ) ≤ hi := by linarith
      exact_mod_cast this
    · exact_mod_cast h3
  have semlo := test_sem b J hb hJlt lo hloR
  have semhi := test_sem b J hb hJlt hi hhiR
  rw [hp] at semlo semhi
  constructor
  · rcases h5 with h5 | h5
    · -- hi = T impossible
      exfalso
      have hlo_ne : lo ≠ -(T : ℚ) := by
        intro e; rw [e, h5] at h1; linarith
      have hlf : test b J lo = false := h4.resolve_left hlo_ne
      have := semlo.2 hlf
      have hhiT : ((hi : ℚ) : ℝ) = T := by rw [h5]; push_cast; rfl
      rw [hhiT, hPT] at hLip
      rw [hhiT] at hdiff
      linarith
    · have := semhi.1 h5
      linarith
  · rcases h4 with h4 | h4
    · exfalso
      have hhi_ne : hi ≠ (T : ℚ) := by
        intro e; rw [e, h4] at h1; linarith
      have htt : test b J hi = true := h5.resolve_left hhi_ne
      have := semhi.1 htt
      have hloT : ((lo : ℚ) : ℝ) = -(T : ℝ) := by rw [h4]; push_cast; rfl
      rw [hloT] at hLip hdiff
      linarith
    · have := semlo.2 h4
      linarith

end L73


namespace L73
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Sampler

noncomputable def jIdx (n : ℕ) (z : ℝ) : ℕ := ⌊Phi z * n⌋₊

lemma measurable_Phi : Measurable Phi := continuous_Phi.measurable

lemma measurable_jIdx (n : ℕ) : Measurable (jIdx n) :=
  Nat.measurable_floor.comp (measurable_Phi.mul_const _)

lemma jIdx_lt (n : ℕ) (hn : 0 < n) (z : ℝ) : jIdx n z < n := by
  unfold jIdx
  rw [Nat.floor_lt (mul_nonneg (Phi_pos z).le (Nat.cast_nonneg n))]
  have : (0:ℝ) < n := by exact_mod_cast hn
  nlinarith [Phi_lt_one z]

lemma jIdx_eq_iff (n : ℕ) (hn : 0 < n) (z : ℝ) (J : ℕ) :
    jIdx n z = J ↔ (J : ℝ) / n ≤ Phi z ∧ Phi z < ((J : ℝ) + 1) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold jIdx
  rw [Nat.floor_eq_iff (mul_nonneg (Phi_pos z).le (Nat.cast_nonneg n)), div_le_iff₀ hn',
    lt_div_iff₀ hn']

lemma exists_quantile (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : ∃ a, Phi a = u := by
  have hP : Phi = WeakSimplex.normalCDF := funext Phi_eq
  have hb := WeakSimplex.tendsto_normalCDF_atBot
  have ht := WeakSimplex.tendsto_normalCDF_atTop
  rw [← hP] at hb ht
  obtain ⟨x, hx⟩ := ((tendsto_order.1 hb).2 u h0).exists
  obtain ⟨y, hy⟩ := ((tendsto_order.1 ht).1 u h1).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_Phi ⟨x, hx.le⟩ ⟨y, hy.le⟩

noncomputable def qt (u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1 then Classical.choose (exists_quantile u h.1 h.2) else 0

lemma Phi_qt (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : Phi (qt u) = u := by
  unfold qt; rw [dif_pos ⟨h0, h1⟩]; exact Classical.choose_spec (exists_quantile u h0 h1)

lemma gam_lt (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    gaussianReal 0 1 {z | Phi z < u} = ENNReal.ofReal u := by
  rcases h0.eq_or_lt with h0 | h0
  · subst h0
    have : {z | Phi z < 0} = ∅ := by
      ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]; exact (Phi_pos z).le
    simp [this]
  rcases h1.eq_or_lt with h1 | h1
  · subst h1
    have : {z | Phi z < 1} = univ := by ext z; simp [Phi_lt_one z]
    simp [this]
  obtain ⟨a, ha⟩ := exists_quantile u h0 h1
  have hset : {z | Phi z < u} = Iio a := by
    ext z; simp only [mem_setOf_eq, mem_Iio]; rw [← ha]; exact strictMono_Phi.lt_iff_lt
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [hset, Iio_ae_eq_Iic.measure_eq, ← ofReal_cdf, ← ha]

lemma cell_measure (n : ℕ) (hn : 0 < n) (J : ℕ) (hJ : J < n) :
    gaussianReal 0 1 {z | jIdx n z = J} = ENNReal.ofReal (1 / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hJ' : (J:ℝ) + 1 ≤ n := by exact_mod_cast hJ
  have hset : {z | jIdx n z = J} = {z | Phi z < ((J:ℝ) + 1) / n} \ {z | Phi z < (J:ℝ) / n} := by
    ext z; simp only [mem_setOf_eq, mem_diff, not_lt]; rw [jIdx_eq_iff n hn]; tauto
  rw [hset, measure_diff (fun z hz => by
      simp only [mem_setOf_eq] at hz ⊢
      exact hz.trans_le (div_le_div_of_nonneg_right (by linarith) hn'.le))
    (show MeasurableSet {z | Phi z < (J:ℝ) / n} from measurable_Phi measurableSet_Iio).nullMeasurableSet
    (measure_ne_top _ _),
    gam_lt _ (by positivity) (by rw [div_le_one hn']; linarith),
    gam_lt _ (by positivity) (by rw [div_le_one hn']; linarith),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

lemma map_jIdx (n : ℕ) (hn : 0 < n) :
    (gaussianReal 0 1).map (jIdx n) =
      ∑ J ∈ Finset.range n, ENNReal.ofReal (1 / n) • Measure.dirac J := by
  rw [Measure.ext_iff_singleton]
  intro J
  rw [Measure.map_apply (measurable_jIdx n) (measurableSet_singleton J), Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton J), smul_eq_mul]
  by_cases hJ : J < n
  · have : jIdx n ⁻¹' {J} = {z | jIdx n z = J} := rfl
    rw [this, cell_measure n hn J hJ, Finset.sum_eq_single J]
    · simp
    · intro j _ hj; simp [Set.indicator, hj]
    · intro h; exact absurd (Finset.mem_range.2 hJ) h
  · have : jIdx n ⁻¹' {J} = ∅ := by
      ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro e; exact hJ (e ▸ jIdx_lt n hn z)
    rw [this, measure_empty]
    symm; apply Finset.sum_eq_zero
    intro j hj
    have : j ≠ J := fun e => hJ (e ▸ Finset.mem_range.1 hj)
    simp [Set.indicator, this]

lemma integral_jIdx (n : ℕ) (hn : 0 < n) (u : ℕ → ℝ) :
    Integrable (fun z => u (jIdx n z)) (gaussianReal 0 1) ∧
    ∫ z, u (jIdx n z) ∂(gaussianReal 0 1) = ∑ J ∈ Finset.range n, (1 / (n:ℝ)) * u J := by
  have hm := map_jIdx n hn
  have hae : AEStronglyMeasurable u ((gaussianReal 0 1).map (jIdx n)) :=
    (measurable_from_nat (f := u)).aestronglyMeasurable
  constructor
  · have : Integrable u ((gaussianReal 0 1).map (jIdx n)) := by
      rw [hm, integrable_finsetSum_measure]
      intro J _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hae (measurable_jIdx n).aemeasurable).1 this
  · rw [← integral_map (measurable_jIdx n).aemeasurable hae, hm,
      integral_finsetSum_measure (fun J _ =>
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- the seed-to-integer bijection -/
def seedEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) :=
  (Equiv.arrowCongr (Equiv.refl (Fin b)) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma seedEquiv_val (b : ℕ) (s : Fin b → Bool) : (seedEquiv b s : ℕ) = seedIndex s := by
  simp only [seedEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, seedIndex]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rcases h : s i <;> simp [finTwoEquiv, h]

lemma seedLaw_eq (b : ℕ) (g : ℕ → ℚ) :
    seedLaw b (fun s => g (seedIndex s)) =
      ∑ J ∈ Finset.range (2 ^ b), ((2 : ENNReal) ^ b)⁻¹ • Measure.dirac ((g J : ℚ) : ℝ) := by
  unfold seedLaw
  rw [← Fin.sum_univ_eq_sum_range (fun J => ((2 : ENNReal) ^ b)⁻¹ • Measure.dirac ((g J : ℚ) : ℝ))]
  exact Fintype.sum_equiv (seedEquiv b) _ _ (fun s => by rw [seedEquiv_val])

lemma normalPDF_neg (x : ℝ) : WeakSimplex.normalPDF (-x) = WeakSimplex.normalPDF x := by
  rw [normalPDF_eq, normalPDF_eq, neg_sq]

lemma inv_sqrt_two_pi_le : (√(2 * π))⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ √(2 * π) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [pi_gt_three])
  rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2

lemma gauss_indicator (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ z, s.indicator f z ∂(gaussianReal 0 1) = ∫ x in s, WeakSimplex.normalPDF x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [← Set.indicator_smul_apply s (gaussianPDFReal 0 1) f]
  rw [integral_indicator hs]
  rfl

lemma integrable_id_g : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
  have := memLp_id_gaussianReal (μ := 0) (v := 1) 1
  have h : Integrable id (gaussianReal 0 1) := memLp_one_iff_integrable.1 (by simpa using this)
  exact h

noncomputable def tl (B : ℝ) (z : ℝ) : ℝ :=
  (Iic (-B)).indicator (fun z => -z) z + (Ioi B).indicator (fun z => z) z

lemma abs_le_tl (B : ℝ) (hB : 0 ≤ B) (z : ℝ) : 0 ≤ tl B z ∧ |z| ≤ B + tl B z := by
  unfold tl
  by_cases h1 : z ∈ Iic (-B)
  · have h2 : z ∉ Ioi B := by simp only [mem_Iic, mem_Ioi, not_lt] at h1 ⊢; linarith
    rw [indicator_of_mem h1, indicator_of_notMem h2]
    simp only [mem_Iic] at h1
    rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
  · rw [indicator_of_notMem h1]
    simp only [mem_Iic, not_le] at h1
    by_cases h2 : z ∈ Ioi B
    · rw [indicator_of_mem h2]; simp only [mem_Ioi] at h2
      rw [abs_of_pos (by linarith)]; constructor <;> linarith
    · rw [indicator_of_notMem h2]; simp only [mem_Ioi, not_lt] at h2
      constructor
      · simp
      · rw [abs_le]; constructor <;> linarith

lemma int_t1 (B : ℝ) : Integrable ((Iic (-B)).indicator (fun z : ℝ => -z)) (gaussianReal 0 1) :=
  integrable_id_g.neg.indicator measurableSet_Iic

lemma int_t2 (B : ℝ) : Integrable ((Ioi B).indicator (fun z : ℝ => z)) (gaussianReal 0 1) :=
  integrable_id_g.indicator measurableSet_Ioi

lemma integrable_tl (B : ℝ) : Integrable (tl B) (gaussianReal 0 1) := (int_t1 B).add (int_t2 B)

lemma integral_tl (B : ℝ) : ∫ z, tl B z ∂(gaussianReal 0 1) = 2 * WeakSimplex.normalPDF B := by
  unfold tl
  rw [integral_add (int_t1 B) (int_t2 B), gauss_indicator _ measurableSet_Iic,
    gauss_indicator _ measurableSet_Ioi]
  have e1 : ∫ x in Iic (-B), WeakSimplex.normalPDF x * -x = WeakSimplex.normalPDF B := by
    have : (fun x => WeakSimplex.normalPDF x * -x) = fun x => -(x * WeakSimplex.normalPDF x) := by
      funext x; ring
    rw [this, integral_neg, WeakSimplex.truncated_first_moment, neg_neg, normalPDF_neg]
  have e2 : ∫ x in Ioi B, WeakSimplex.normalPDF x * x = WeakSimplex.normalPDF B := by
    have := integral_comp_neg_Iic (-B) (fun x => WeakSimplex.normalPDF x * x)
    rw [neg_neg] at this
    rw [← this]
    simp_rw [normalPDF_neg]
    exact e1
  rw [e1, e2]; ring

lemma sum_u (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℝ) (K : ℝ) :
    ∑ J ∈ Finset.range n, ((if 1 ≤ J ∧ J + 2 ≤ n then a (J + 1) - a J else 0) +
      (if 1 ≤ J ∧ J + 2 ≤ n then 0 else 1) * K) = (a (n - 1) - a 1) + 2 * K := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ i ∈ Finset.range m, ((if 1 ≤ i + 1 ∧ i + 1 + 2 ≤ m + 2 then a (i + 1 + 1) - a (i + 1)
      else 0) + (if 1 ≤ i + 1 ∧ i + 1 + 2 ≤ m + 2 then 0 else 1) * K) =
      ∑ i ∈ Finset.range m, (a (i + 1 + 1) - a (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : 1 ≤ i + 1 ∧ i + 1 + 2 ≤ m + 2 := ⟨by omega, by have := Finset.mem_range.1 hi; omega⟩
    rw [if_pos this, if_pos this]; ring
  rw [hmid, Finset.sum_range_sub (fun i => a (i + 1))]
  have c1 : ¬ (1 ≤ m + 1 ∧ m + 1 + 2 ≤ m + 2) := by omega
  have c0 : ¬ (1 ≤ 0 ∧ 0 + 2 ≤ m + 2) := by omega
  rw [if_neg c1, if_neg c1, if_neg c0, if_neg c0, show m + 2 - 1 = m + 1 by omega]
  ring

lemma pt_bound (n : ℕ) (hn : 0 < n) (g : ℕ → ℚ) (T B : ℝ) (hB : 0 ≤ B)
    (hg1 : ∀ J, |((g J : ℚ) : ℝ)| ≤ T)
    (hg2 : ∀ J, 1 ≤ J → J + 2 ≤ n →
      (J : ℝ) / n ≤ Phi (g J) ∧ Phi (g J) ≤ ((J : ℝ) + 1) / n) (z : ℝ) :
    |z - ((g (jIdx n z) : ℚ) : ℝ)| ≤
      ((if 1 ≤ jIdx n z ∧ jIdx n z + 2 ≤ n then
          qt (((jIdx n z + 1 : ℕ) : ℝ) / n) - qt ((jIdx n z : ℝ) / n) else 0) +
        (if 1 ≤ jIdx n z ∧ jIdx n z + 2 ≤ n then 0 else 1) * (B + T)) + tl B z := by
  set J := jIdx n z with hJdef
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨htl0, htl⟩ := abs_le_tl B hB z
  by_cases hJ : 1 ≤ J ∧ J + 2 ≤ n
  · rw [if_pos hJ, if_pos hJ, zero_mul, add_zero]
    have hz := (jIdx_eq_iff n hn z J).1 hJdef.symm
    have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast hJ.1
    have hJ2 : (J:ℝ) + 2 ≤ n := by exact_mod_cast hJ.2
    have hPa : Phi (qt ((J : ℝ) / n)) = (J : ℝ) / n :=
      Phi_qt _ (by positivity) (by rw [div_lt_one hn']; linarith)
    have hPa1 : Phi (qt (((J + 1 : ℕ) : ℝ) / n)) = ((J : ℝ) + 1) / n := by
      push_cast; exact Phi_qt _ (by positivity) (by rw [div_lt_one hn']; linarith)
    obtain ⟨hg2a, hg2b⟩ := hg2 J hJ.1 hJ.2
    have h1 : qt ((J : ℝ) / n) ≤ z := strictMono_Phi.le_iff_le.1 (by rw [hPa]; exact hz.1)
    have h2 : z ≤ qt (((J + 1 : ℕ) : ℝ) / n) :=
      (strictMono_Phi.lt_iff_lt.1 (by rw [hPa1]; exact hz.2)).le
    have h3 : qt ((J : ℝ) / n) ≤ ((g J : ℚ) : ℝ) := strictMono_Phi.le_iff_le.1 (by rw [hPa]; exact hg2a)
    have h4 : ((g J : ℚ) : ℝ) ≤ qt (((J + 1 : ℕ) : ℝ) / n) :=
      strictMono_Phi.le_iff_le.1 (by rw [hPa1]; exact hg2b)
    rw [abs_sub_le_iff]; constructor <;> linarith
  · rw [if_neg hJ, if_neg hJ, zero_add, one_mul]
    have := hg1 J
    calc |z - ((g J : ℚ) : ℝ)| ≤ |z| + |((g J : ℚ) : ℝ)| := abs_sub _ _
      _ ≤ (B + tl B z) + T := add_le_add htl this
      _ = (B + T) + tl B z := by ring

theorem coupling_of_bracket (b : ℕ) (hb : 2 ≤ b) (g : ℕ → ℚ) (T : ℝ)
    (hT : T ≤ 2 * (√((b : ℝ) + 1) + 1))
    (hg1 : ∀ J, |((g J : ℚ) : ℝ)| ≤ T)
    (hg2 : ∀ J : ℕ, 1 ≤ J → J + 2 ≤ 2 ^ b →
      (J : ℝ) / 2 ^ b ≤ Phi (g J) ∧ Phi (g J) ≤ ((J : ℝ) + 1) / 2 ^ b) :
    ∃ pm : Measure (ℝ × ℝ), IsProbabilityMeasure pm ∧
      pm.map Prod.fst = gaussianReal 0 1 ∧ pm.map Prod.snd = seedLaw b (fun s => g (seedIndex s)) ∧
      Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) pm ∧
      ∫ p, |p.1 - p.2| ∂pm ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) ∧
      ∀ N : ℕ,
        (Measure.pi fun _ : Fin N => pm).map (fun ω j => (ω j).1) =
            Measure.pi (fun _ : Fin N => gaussianReal 0 1) ∧
        (Measure.pi fun _ : Fin N => pm).map (fun ω j => (ω j).2) =
            Measure.pi (fun _ : Fin N => seedLaw b (fun s => g (seedIndex s))) ∧
        ∀ j : Fin N, ∫ ω, |(ω j).1 - (ω j).2| ∂(Measure.pi fun _ : Fin N => pm) ≤
            20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) := by
  set n : ℕ := 2 ^ b with hn_def
  have hn : 0 < n := by positivity
  have hn4 : 4 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    simpa [hn_def] using this
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn4R : (4:ℝ) ≤ n := by exact_mod_cast hn4
  have hnR : (n : ℝ) = 2 ^ b := by simp [hn_def]
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  set gR : ℕ → ℝ := fun J => ((g J : ℚ) : ℝ) with hgR
  set F : ℝ → ℝ := fun z => gR (jIdx n z) with hFdef
  have hF : Measurable F := (measurable_from_nat (f := gR)).comp (measurable_jIdx n)
  set φm : ℝ → ℝ × ℝ := fun z => (z, F z) with hφm
  have hφ : Measurable φm := measurable_id.prodMk hF
  set pm : Measure (ℝ × ℝ) := γ.map φm with hpm
  haveI hpmP : IsProbabilityMeasure pm := Measure.isProbabilityMeasure_map hφ.aemeasurable
  have hfst : pm.map Prod.fst = γ := by
    rw [hpm, Measure.map_map measurable_fst hφ]; exact Measure.map_id
  have hsnd : pm.map Prod.snd = seedLaw b (fun s => g (seedIndex s)) := by
    rw [hpm, Measure.map_map measurable_snd hφ, seedLaw_eq]
    have : (Prod.snd ∘ φm) = gR ∘ jIdx n := rfl
    rw [this, ← Measure.map_map measurable_from_nat (measurable_jIdx n), map_jIdx n hn]
    ext S hS
    rw [Measure.map_apply measurable_from_nat hS, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurable_from_nat hS),
      Measure.dirac_apply' _ hS]
    congr 1
    · rw [one_div, ENNReal.ofReal_inv_of_pos hn', hnR, ENNReal.ofReal_pow (by norm_num)]; simp
  -- the integral bound
  set B : ℝ := √(2 * b) with hBdef
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : 0 ≤ B := sqrt_nonneg _
  have hBsq : B ^ 2 = 2 * b := sq_sqrt (by positivity)
  have hB1 : 1 ≤ B := by nlinarith
  set a : ℕ → ℝ := fun J => qt ((J : ℝ) / n) with ha
  set u : ℕ → ℝ := fun J => (if 1 ≤ J ∧ J + 2 ≤ n then a (J + 1) - a J else 0) +
      (if 1 ≤ J ∧ J + 2 ≤ n then 0 else 1) * (B + T) with hu
  have hg2' : ∀ J, 1 ≤ J → J + 2 ≤ n →
      (J : ℝ) / n ≤ Phi (g J) ∧ Phi (g J) ≤ ((J : ℝ) + 1) / n := by
    intro J h1 h2; rw [hnR]; exact hg2 J h1 h2
  have hpt : ∀ z, |z - F z| ≤ u (jIdx n z) + tl B z := fun z => pt_bound n hn g T B hB0 hg1 hg2' z
  obtain ⟨hui, huint⟩ := integral_jIdx n hn u
  have hInt : Integrable (fun z => |z - F z|) γ :=
    Integrable.mono' (hui.add (integrable_tl B)) ((measurable_id.sub hF).abs.aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hpt z)
  have hsum : ∑ J ∈ Finset.range n, (1 / (n:ℝ)) * u J =
      (1 / (n:ℝ)) * ((a (n - 1) - a 1) + 2 * (B + T)) := by
    rw [← Finset.mul_sum]; congr 1; exact sum_u n (by omega) a (B + T)
  -- tail estimates
  have hexp : exp (-(b:ℝ)) ≤ 1 / (n:ℝ) := by
    rw [hnR, one_div, ← inv_pow]; exact exp_neg_le_two_pow le_rfl
  have hPhiB : Phi (-B) ≤ 1 / (n:ℝ) := by
    refine (Phi_neg_le_exp hB1).trans ?_
    rw [hBsq, show -(2 * (b:ℝ)) / 2 = -(b:ℝ) by ring]; exact hexp
  have hpdf : 2 * WeakSimplex.normalPDF B ≤ 1 / (n:ℝ) := by
    rw [normalPDF_eq, hBsq, show -(2 * (b:ℝ)) / 2 = -(b:ℝ) by ring]
    have := inv_sqrt_two_pi_le
    have he : 0 < exp (-(b:ℝ)) := exp_pos _
    nlinarith
  have hn1 : (1:ℝ) / n < 1 := by rw [div_lt_one hn']; linarith
  have ha1 : -B ≤ a 1 := by
    have : Phi (a 1) = 1 / n := by simp only [ha, Nat.cast_one]; exact Phi_qt _ (by positivity) hn1
    exact strictMono_Phi.le_iff_le.1 (by rw [this]; exact hPhiB)
  have haN : a (n - 1) ≤ B := by
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have : Phi (a (n - 1)) = 1 - 1 / n := by
      simp only [ha]; rw [hc, Phi_qt _ (by rw [lt_div_iff₀ hn']; linarith)
        (by rw [div_lt_one hn']; linarith)]
      field_simp
    have hPB : 1 - 1 / (n:ℝ) ≤ Phi B := by
      have := Phi_neg B; linarith
    exact strictMono_Phi.le_iff_le.1 (by rw [this]; exact hPB)
  have hbound : ∫ z, |z - F z| ∂γ ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) := by
    calc ∫ z, |z - F z| ∂γ ≤ ∫ z, (u (jIdx n z) + tl B z) ∂γ :=
          integral_mono hInt (hui.add (integrable_tl B)) hpt
      _ = (1 / (n:ℝ)) * ((a (n - 1) - a 1) + 2 * (B + T)) + 2 * WeakSimplex.normalPDF B := by
          rw [integral_add hui (integrable_tl B), huint, hsum, integral_tl]
      _ ≤ (1 / (n:ℝ)) * (4 * B + 2 * T + 1) := by
          have := mul_le_mul_of_nonneg_left
            (show a (n - 1) - a 1 + 2 * (B + T) ≤ 4 * B + 2 * T by linarith)
            (le_of_lt (by positivity : (0:ℝ) < 1 / n))
          linarith
      _ ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) := by
          have hzp : (2 : ℝ) ^ (-(b : ℤ)) = 1 / (n:ℝ) := by
            rw [zpow_neg, zpow_natCast, hnR, one_div]
          rw [hzp, mul_comm (20 * √(b:ℝ))]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsb : √((b:ℝ) + 1) ≤ √(b:ℝ) + 1 := by
            exact Real.sqrt_le_iff.2 ⟨by positivity,
              by nlinarith [sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b), sqrt_nonneg (b:ℝ)]⟩
          have hB2 : B = √2 * √(b:ℝ) := by rw [hBdef, Real.sqrt_mul (by norm_num)]
          have hs2 : √(2:ℝ) ≤ 3 / 2 := by
            exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have hsb1 : 1 ≤ √(b:ℝ) := by rw [Real.one_le_sqrt]; linarith
          rw [hB2]; nlinarith [sqrt_nonneg (b:ℝ)]
  have hcont : Continuous (fun p : ℝ × ℝ => |p.1 - p.2|) := by fun_prop
  have hIpm : Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) pm :=
    (integrable_map_measure hcont.aestronglyMeasurable hφ.aemeasurable).2 hInt
  have hEpm : ∫ p, |p.1 - p.2| ∂pm = ∫ z, |z - F z| ∂γ :=
    integral_map hφ.aemeasurable hcont.aestronglyMeasurable
  refine ⟨pm, hpmP, hfst, hsnd, hIpm, hEpm ▸ hbound, fun N => ⟨?_, ?_, fun j => ?_⟩⟩
  · haveI : ∀ _ : Fin N, SigmaFinite (pm.map Prod.fst) := fun _ => by rw [hfst]; infer_instance
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable), hfst]
  · haveI : IsProbabilityMeasure (pm.map Prod.snd) :=
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable), hsnd]
  · have hmp := measurePreserving_eval (fun _ : Fin N => pm) j
    have := integral_map (μ := Measure.pi fun _ : Fin N => pm) (φ := fun ω => ω j)
      (measurable_pi_apply j).aemeasurable (f := fun p : ℝ × ℝ => |p.1 - p.2|)
      (by rw [show (fun ω : Fin N → ℝ × ℝ => ω j) = Function.eval j from rfl, hmp.map_eq]
          exact hcont.aestronglyMeasurable)
    rw [← this, show (fun ω : Fin N → ℝ × ℝ => ω j) = Function.eval j from rfl, hmp.map_eq, hEpm]
    exact hbound

end L73

end L73Aux

open MeasureTheory ProbabilityTheory
open STOC2027BoolCSP.Approximation

theorem solution (b : ℕ) (hb : 2 ≤ b) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = seedLaw b (Sampler.sampleOut b) ∧
      Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) π ∧
      ∫ p, |p.1 - p.2| ∂π ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) ∧
      ∀ N : ℕ,
        (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).1) =
            Measure.pi (fun _ : Fin N => gaussianReal 0 1) ∧
        (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).2) =
            Measure.pi (fun _ : Fin N => seedLaw b (Sampler.sampleOut b)) ∧
        ∀ j : Fin N, ∫ ω, |(ω j).1 - (ω j).2| ∂(Measure.pi fun _ : Fin N => π) ≤
            20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) := by
  have hbr := L73.bracket b hb
  have hT : ((Sampler.radius b : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((b : ℝ) + 1) + 1) := by
    have h := Real.nat_sqrt_le_real_sqrt (a := b + 1)
    simp only [Sampler.radius]; push_cast at h ⊢; linarith
  exact L73.coupling_of_bracket b hb (Sampler.sampleJ b) (Sampler.radius b) hT
    (fun J => (hbr J).1) (fun J h1 h2 => (hbr J).2 h1 h2)
