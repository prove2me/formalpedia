-- Prove2me | solution 1 for RecGaussColoring.Main.T15.threshold_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:04:46.773164+00:00
-- url     : https://prove2.me/submissions/aabc94b3-fcf9-4660-bb42-d8d3c6789cd1

import Mathlib
import Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt
import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding

section T15HAux
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Interval

namespace T15H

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


/-! ### New analytic lemmas for the threshold -/

lemma pow_div_fact_geom (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (h : 8 * x ≤ N + 1) :
    ∀ j : ℕ, x ^ (N + j) / ((N + j).factorial : ℝ) ≤ x ^ N / (N.factorial : ℝ) * (1 / 8) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hf : ((N + (j + 1)).factorial : ℝ) = ((N : ℝ) + j + 1) * (N + j).factorial := by
      rw [show N + (j + 1) = (N + j) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have hpos : (0:ℝ) < (N + j).factorial := by exact_mod_cast Nat.factorial_pos _
    have hj : (0:ℝ) ≤ j := j.cast_nonneg
    have hq : x / ((N:ℝ) + j + 1) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc x ^ (N + (j + 1)) / ((N + (j + 1)).factorial : ℝ)
        = x ^ (N + j) / ((N + j).factorial : ℝ) * (x / ((N:ℝ) + j + 1)) := by
          rw [hf, show N + (j + 1) = (N + j) + 1 by ring, pow_succ]; field_simp
      _ ≤ x ^ N / (N.factorial : ℝ) * (1 / 8) ^ j * (1 / 8) :=
          mul_le_mul ih hq (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring

lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have h2 : exp (1:ℝ) < 4 := by have := exp_one_lt_d9; linarith
  nlinarith [exp_pos (1/2 : ℝ)]

lemma exp_le_two_pow (C : ℕ) : exp ((C : ℝ) / 2) ≤ 2 ^ C := by
  rw [show (C : ℝ) / 2 = C * (1 / 2) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le exp_half_le_two C

lemma size_ge (n : ℕ) (hn : 256 ≤ n) : 9 ≤ Nat.size n := by
  by_contra h
  have := (Nat.size_le).1 (show Nat.size n ≤ 8 by omega)
  omega

open RecGaussColoring.Main.T15 in
/-- Taylor truncation error for `S` on `[-T, T]`. -/
lemma S_err' (n : ℕ) (x : ℚ) (hx : |(x : ℝ)| ≤ thrRad n) :
    |Sg x - taylorS (thrTerms n) x| ≤ (1 / 2 : ℝ) ^ (5 * Nat.size n + 8) := by
  set T := thrRad n with hTdef
  set s := Nat.size n with hs
  set m := thrTerms n + 1 with hm
  set C := T * T with hC
  have hT1 : 1 ≤ T := by simp only [hTdef, thrRad]; omega
  have hmdef : m = 4 * C + (4 * C + 8 * s + 17) := by
    simp only [hm, thrTerms, hC, hTdef, hs]; ring
  rw [taylor_eq, Sg, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ => exp (-(t ^ 2) / 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ =>
      ∑ j ∈ Finset.range (thrTerms n + 1), (-(t ^ 2) / 2) ^ j / (j.factorial : ℝ)).intervalIntegrable _ _)]
  set M : ℝ := ((T:ℝ) ^ 2 / 2) ^ m / m.factorial * 2 with hM
  have hbd : ∀ t ∈ Ι (0:ℝ) x, ‖exp (-(t ^ 2) / 2) -
      ∑ j ∈ Finset.range (thrTerms n + 1), (-(t ^ 2) / 2) ^ j / (j.factorial : ℝ)‖ ≤ M := by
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
      have : T * T ≤ m := by rw [hmdef]; omega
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
  -- bound M * |x| ≤ M * T
  have hM0 : 0 ≤ M := by positivity
  have hxT : |(x:ℝ)| ≤ T := hx
  have hT2 : ((T:ℝ) ^ 2 / 2) = (C : ℝ) / 2 := by rw [hC]; push_cast; ring
  have hgeom := pow_div_fact_geom ((C:ℝ) / 2) (by positivity) (4 * C) (by push_cast; linarith)
      (4 * C + 8 * s + 17)
  rw [← hmdef] at hgeom
  have hexp := (pow_div_factorial_le_exp (x := (C:ℝ)/2) (by positivity) (4 * C))
  have hTC : (T : ℝ) ≤ 2 ^ C := by
    have h1 : T ≤ C := by rw [hC]; nlinarith
    have h2 : C < 2 ^ C := Nat.lt_two_pow_self
    exact_mod_cast (by omega : T ≤ 2 ^ C)
  have hE := exp_le_two_pow C
  have key : M * T ≤ 2 * 2 ^ C * (1 / 8 : ℝ) ^ (4 * C + 8 * s + 17) * 2 ^ C := by
    rw [hM, hT2]
    have : ((C:ℝ) / 2) ^ m / (m.factorial : ℝ) ≤ 2 ^ C * (1 / 8) ^ (4 * C + 8 * s + 17) := by
      refine hgeom.trans ?_
      gcongr
      exact hexp.trans hE
    have h8 : (0:ℝ) ≤ (1/8 : ℝ) ^ (4 * C + 8 * s + 17) := by positivity
    calc ((C:ℝ) / 2) ^ m / (m.factorial : ℝ) * 2 * T
        ≤ (2 ^ C * (1 / 8) ^ (4 * C + 8 * s + 17)) * 2 * 2 ^ C := by gcongr
      _ = _ := by ring
  have hfin : 2 * 2 ^ C * (1 / 8 : ℝ) ^ (4 * C + 8 * s + 17) * 2 ^ C ≤ (1 / 2 : ℝ) ^ (5 * s + 8) := by
    have e1 : (1 / 8 : ℝ) ^ (4 * C + 8 * s + 17) = (1 / 2) ^ (2 * C + 1) * (1 / 2) ^ (10 * C + 24 * s + 50) := by
      rw [← pow_add, show (1/8 : ℝ) = (1/2) ^ 3 by norm_num, ← pow_mul]; congr 1; ring
    have e2 : (2 : ℝ) * 2 ^ C * 2 ^ C * (1 / 2) ^ (2 * C + 1) = 1 := by
      rw [show (2:ℝ) * 2 ^ C * 2 ^ C = 2 ^ (2 * C + 1) by ring, ← mul_pow]; norm_num
    have e3 : (1 / 2 : ℝ) ^ (10 * C + 24 * s + 50) ≤ (1 / 2) ^ (5 * s + 8) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc 2 * 2 ^ C * (1 / 8 : ℝ) ^ (4 * C + 8 * s + 17) * 2 ^ C
        = (2 * 2 ^ C * 2 ^ C * (1 / 2) ^ (2 * C + 1)) * (1 / 2) ^ (10 * C + 24 * s + 50) := by
          rw [e1]; ring
      _ ≤ _ := by rw [e2, one_mul]; exact e3
  calc M * |(x:ℝ)| ≤ M * T := mul_le_mul_of_nonneg_left hxT hM0
    _ ≤ _ := key.trans hfin

open RecGaussColoring.Main.T15 in
lemma tail_T (n : ℕ) (hs : 9 ≤ Nat.size n) :
    Phi (-(thrRad n : ℝ)) ≤ (1 / 2 : ℝ) ^ (5 * Nat.size n + 10) := by
  have hT : (1 : ℝ) ≤ thrRad n := by
    have : 1 ≤ thrRad n := by simp only [thrRad]; omega
    exact_mod_cast this
  refine (Phi_neg_le_exp hT).trans ?_
  rw [show -((thrRad n : ℝ) ^ 2) / 2 = -((thrRad n : ℝ) ^ 2 / 2) by ring,
    show (1/2 : ℝ) = 2⁻¹ by norm_num]
  apply exp_neg_le_two_pow
  have hs' : (9:ℝ) ≤ Nat.size n := by exact_mod_cast hs
  simp only [thrRad]; push_cast; nlinarith

lemma sqrt_two_pi_bounds : (2:ℝ) ≤ √(2 * π) ∧ √(2 * π) ≤ 4 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [pi_gt_three])
  · rw [Real.sqrt_le_left (by norm_num)]; nlinarith [pi_lt_d2]

lemma K_bounds : (1/4 : ℝ) ≤ (√(2 * π))⁻¹ ∧ (√(2 * π))⁻¹ ≤ 1/2 := by
  obtain ⟨h1, h2⟩ := sqrt_two_pi_bounds
  have hp : 0 < √(2 * π) := by linarith
  constructor
  · rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hp]; linarith
  · rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num)]; linarith


open RecGaussColoring.Main RecGaussColoring.Main.T15

lemma PhiTail_eq (x : ℝ) : PhiTail x = 1 - Phi x := rfl

lemma PhiTail_anti {x y : ℝ} (h : x ≤ y) : PhiTail y ≤ PhiTail x := by
  rw [PhiTail_eq, PhiTail_eq]; linarith [strictMono_Phi.monotone h]

lemma continuous_PhiTail : Continuous PhiTail := by
  have : PhiTail = fun x => 1 - Phi x := rfl
  rw [this]; exact continuous_const.sub continuous_Phi

/-- Slope bound for the Gaussian tail on `[x, y] ⊆ [0, ∞)`. -/
lemma slope (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (√(2 * π))⁻¹ * (y - x) * exp (-(y ^ 2) / 2) ≤ PhiTail x - PhiTail y := by
  rw [PhiTail_eq, PhiTail_eq, Phi_eq_S, Phi_eq_S]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => exp (-(t ^ 2) / 2)) volume a b :=
    fun a b => (by fun_prop : Continuous fun t : ℝ => exp (-(t ^ 2) / 2)).intervalIntegrable _ _
  have hsub : Sg y - Sg x = ∫ t in x..y, exp (-(t ^ 2) / 2) := by
    simp only [Sg]; exact intervalIntegral.integral_interval_sub_left (hint 0 y) (hint 0 x)
  have hmono : ∫ t in x..y, exp (-(y ^ 2) / 2) ≤ ∫ t in x..y, exp (-(t ^ 2) / 2) := by
    apply intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hint x y)
    intro t ht
    apply exp_le_exp.2
    have : t ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (hx.trans ht.1) ht.2 2
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hK : 0 ≤ (√(2 * π))⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hmono hK
  rw [← hsub] at this
  linarith

lemma approx_err (n : ℕ) (hs : 9 ≤ Nat.size n) (x : ℚ) (hx0 : 0 ≤ (x:ℝ))
    (hxT : (x:ℝ) ≤ thrRad n) :
    |((tailApprox n x : ℚ) : ℝ) - PhiTail x| ≤ (1/2 : ℝ) ^ (5 * Nat.size n) / 32 := by
  set s := Nat.size n with hsdef
  set T : ℝ := (thrRad n : ℝ) with hT
  set K : ℝ := (√(2 * π))⁻¹ with hK
  obtain ⟨hK1, hK2⟩ := K_bounds
  set u : ℝ := (1/2 : ℝ) ^ (5 * s) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : ∀ y : ℚ, |(y:ℝ)| ≤ T → |Sg y - taylorS (thrTerms n) y| ≤ u / 256 := by
    intro y hy
    have := S_err' n y hy
    have e : (1/2 : ℝ) ^ (5 * s + 8) = u / 256 := by rw [hu, pow_add]; ring
    rw [← e]; exact this
  have hTq : ((thrRad n : ℚ) : ℝ) = T := by rw [hT]; push_cast; rfl
  have hT0 : 0 ≤ T := by positivity
  have heT := he (thrRad n : ℚ) (by rw [hTq, abs_of_nonneg hT0])
  have hex := he x (by rw [abs_of_nonneg hx0]; exact hxT)
  rw [hTq] at heT
  have hη' : Phi (-T) ≤ u / 1024 := by
    have e : (1/2 : ℝ) ^ (5 * s + 10) = u / 1024 := by rw [hu, pow_add]; ring
    rw [← e]; exact tail_T n hs
  have hPT := Phi_eq_S T
  have hPx := Phi_eq_S x
  have hneg := Phi_neg T
  have hPT1 := Phi_lt_one T
  have hPx1 := Phi_lt_one x
  have hPx0 : Phi 0 ≤ Phi x := strictMono_Phi.monotone hx0
  rw [Phi_zero] at hPx0
  have hcast : ((tailApprox n x : ℚ) : ℝ) =
      (1 - (taylorS (thrTerms n) x : ℝ) / (taylorS (thrTerms n) (thrRad n : ℚ) : ℝ)) / 2 := by
    simp only [tailApprox]; push_cast; ring
  rw [hcast, PhiTail_eq, hPx]
  set Lx : ℝ := (taylorS (thrTerms n) x : ℝ) with hLx
  set LT : ℝ := (taylorS (thrTerms n) (thrRad n : ℚ) : ℝ) with hLT
  set SI := Sg x with hSI
  set ST := Sg T with hST
  rw [← hK] at hPT hPx
  obtain ⟨hx1, hx2⟩ := abs_le.1 hex
  obtain ⟨hT1, hT2⟩ := abs_le.1 heT
  rw [← hK] at hK1 hK2 ⊢
  clear_value Lx LT SI ST K u T
  have hKpos : 0 < K := by linarith
  have hKST : 1/2 - u/1024 ≤ K * ST := by linarith
  have hKST2 : K * ST < 1/2 := by linarith
  have hKSI0 : 0 ≤ K * SI := by linarith
  have hKSI1 : K * SI < 1/2 := by linarith
  have hSI0 : 0 ≤ SI := (mul_nonneg_iff_of_pos_left hKpos).1 hKSI0
  have hST0 : 0 < ST := (mul_pos_iff_of_pos_left hKpos).1 (by linarith)
  have hSI2 : SI ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hK1 hSI0; linarith
  have hST1 : 1 - u/512 ≤ ST := by
    have := mul_le_mul_of_nonneg_right hK2 hST0.le; linarith
  have hLT : 1/2 ≤ LT := by linarith
  have hLTpos : 0 < LT := by linarith
  have hrw : (1 - Lx / LT) / 2 - (1 - (1/2 + K * SI)) = (2 * K * SI * LT - Lx) / (2 * LT) := by
    field_simp; ring
  rw [hrw, abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * LT), div_le_iff₀ (by linarith)]
  have hA : 2 * K * SI * LT - Lx =
      2 * (K * SI) * (LT - ST) + SI * (2 * (K * ST) - 1) + (SI - Lx) := by ring
  have h2K : 2 * (K * SI) ≤ 1 := by linarith
  have hu256 : 0 ≤ u / 256 := by positivity
  have hm := mul_le_of_le_one_left hu256 h2K
  have b1 : 2 * (K * SI) * (LT - ST) ≤ u / 256 := by
    have : 2 * (K * SI) * (LT - ST) ≤ 2 * (K * SI) * (u / 256) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have b2 : -(u / 256) ≤ 2 * (K * SI) * (LT - ST) := by
    have : 2 * (K * SI) * (-(u / 256)) ≤ 2 * (K * SI) * (LT - ST) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : 2 * (K * SI) * (-(u / 256)) = -(2 * (K * SI) * (u / 256)) := by ring
    linarith
  have b3 : SI * (2 * (K * ST) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hSI0 (by linarith)
  have b4 : -(4 * (u / 1024)) ≤ SI * (2 * (K * ST) - 1) := by
    have h1 : SI * (-(2 * (u / 1024))) ≤ SI * (2 * (K * ST) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hSI0
    have h2 : SI * (2 * (u / 1024)) ≤ 2 * (2 * (u / 1024)) :=
      mul_le_mul_of_nonneg_right hSI2 (by positivity)
    have e : SI * (-(2 * (u / 1024))) = -(SI * (2 * (u / 1024))) := by ring
    linarith
  have hR : u / 32 ≤ u / 32 * (2 * LT) := by
    have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2 * LT by linarith) (show 0 ≤ u / 32 by positivity)
    linarith
  rw [hA, abs_le]
  constructor <;> linarith

/-- The cleared bisection test is the comparison `τ ≤ tailApprox`. -/
lemma tau_pow (c : ℚ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℝ) ^ (-1/(5+3*(c:ℝ)))) ^ (thrExp c) * (n:ℝ) ^ c.den = 1 := by
  have hnum : 0 < c.num := Rat.num_pos.2 hc
  have hden : (0:ℝ) < c.den := by exact_mod_cast c.pos
  have hE : ((thrExp c : ℕ) : ℝ) = 5 * c.den + 3 * c.num := by
    simp only [thrExp]; push_cast
    have : ((c.num.toNat : ℕ) : ℝ) = (c.num : ℝ) := by
      have h := Int.toNat_of_nonneg hnum.le
      exact_mod_cast h
    rw [this]
  have hc' : (c : ℝ) = c.num / c.den := Rat.cast_def c
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, hE, hc']
  have hnumr : (0:ℝ) < c.num := by exact_mod_cast hnum
  have hexp : -1 / (5 + 3 * ((c.num:ℝ) / c.den)) * (5 * c.den + 3 * c.num) = -(c.den:ℝ) := by
    field_simp
  rw [hexp, Real.rpow_neg hn0, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]

lemma thrTest_iff (c : ℚ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) (x : ℚ) :
    thrTest c n x = true ↔ (n:ℝ) ^ (-1/(5+3*(c:ℝ))) ≤ ((tailApprox n x : ℚ) : ℝ) := by
  set τ : ℝ := (n:ℝ) ^ (-1/(5+3*(c:ℝ))) with hτ
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hnpos _
  have hid := tau_pow c hc n hn
  rw [← hτ] at hid
  have hE0 : thrExp c ≠ 0 := by
    simp only [thrExp]; have := c.pos; omega
  simp only [thrTest, decide_eq_true_iff]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  set A : ℝ := ((tailApprox n x : ℚ) : ℝ)
  have hN : (0:ℝ) < (n:ℝ) ^ c.den := by positivity
  constructor
  · intro h
    have h1 : τ ^ thrExp c ≤ (max 0 A) ^ thrExp c := by
      have := mul_le_mul_of_nonneg_left h (le_of_lt (pow_pos hτ0 (thrExp c)))
      nlinarith
    have h2 : τ ≤ max 0 A := (pow_le_pow_iff_left₀ hτ0.le (le_max_left _ _) hE0).1 h1
    rcases le_max_iff.1 h2 with h3 | h3
    · linarith
    · exact h3
  · intro h
    have h2 : τ ≤ max 0 A := le_max_of_le_right h
    have h1 : τ ^ thrExp c ≤ (max 0 A) ^ thrExp c := pow_le_pow_left₀ hτ0.le h2 _
    nlinarith

lemma bisect_inv (c : ℚ) (n : ℕ) (k : ℕ) :
    0 ≤ (thrBisect c n k).1 ∧ (thrBisect c n k).2 ≤ (thrRad n : ℚ) ∧
    (thrBisect c n k).2 - (thrBisect c n k).1 = (thrRad n : ℚ) / 2 ^ k ∧
    ((thrBisect c n k).1 = 0 ∨ thrTest c n (thrBisect c n k).1 = true) ∧
    ((thrBisect c n k).2 = thrRad n ∨ thrTest c n (thrBisect c n k).2 = false) := by
  induction k with
  | zero => simp [thrBisect]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hw : 0 ≤ (thrBisect c n k).2 - (thrBisect c n k).1 := by rw [h3]; positivity
    simp only [thrBisect]
    split_ifs with h
    · refine ⟨by linarith, h2, ?_, Or.inr h, h5⟩
      rw [pow_succ, ← div_div, ← h3]; ring
    · refine ⟨h1, by linarith, ?_, h4, Or.inr (by simpa using h)⟩
      rw [pow_succ, ← div_div, ← h3]; ring

lemma exp_neg_half_ge : (1/2 : ℝ) ≤ exp (-(1/2)) := by
  rw [exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (exp_pos _)]
  linarith [exp_half_le_two]

lemma exp_neg_one_ge : (1/3 : ℝ) ≤ exp (-1) := by
  rw [exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (exp_pos _)]
  have := exp_one_lt_d9; linarith

lemma tau_lt_half (c : ℚ) (hc : 0 < c) (n : ℕ) (hnE : 2 ^ thrExp c + 1 ≤ n) :
    (n:ℝ) ^ (-1/(5+3*(c:ℝ))) < 1/2 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 _) hnE)
  have hnpos : (0:ℝ) < n := by linarith
  set τ : ℝ := (n:ℝ) ^ (-1/(5+3*(c:ℝ))) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hnpos _
  have hid := tau_pow c hc n (le_trans (Nat.le_add_left 1 _) hnE)
  rw [← hτ] at hid
  have hE0 : thrExp c ≠ 0 := by simp only [thrExp]; have := c.pos; omega
  have hnden : (n:ℝ) ≤ (n:ℝ) ^ c.den := le_self_pow₀ hn1 (by have := c.pos; omega)
  have h2E : (2:ℝ) ^ thrExp c < n := by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hnE)
  have hp : 0 < τ ^ thrExp c := pow_pos hτ0 _
  have h1 : τ ^ thrExp c * (2:ℝ) ^ thrExp c < 1 := by
    calc τ ^ thrExp c * (2:ℝ) ^ thrExp c < τ ^ thrExp c * n :=
          mul_lt_mul_of_pos_left h2E hp
      _ ≤ τ ^ thrExp c * (n:ℝ) ^ c.den := mul_le_mul_of_nonneg_left hnden hp.le
      _ = 1 := hid
  have h2 : τ ^ thrExp c < (1/2 : ℝ) ^ thrExp c := by
    rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]; exact h1
  exact (pow_lt_pow_iff_left₀ hτ0.le (by norm_num) hE0).1 h2

lemma inv_le_tau_sq (c : ℚ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) :
    1 / (n:ℝ) ≤ ((n:ℝ) ^ (-1/(5+3*(c:ℝ)))) ^ 2 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hcR : (0:ℝ) < c := by exact_mod_cast hc
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
  have hle : (-1:ℝ) ≤ -1 / (5 + 3 * (c:ℝ)) * ((2:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; push_cast; nlinarith
  calc 1 / (n:ℝ) = (n:ℝ) ^ (-1:ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hle

lemma u_le (n : ℕ) (hn : 1 ≤ n) : (1/2 : ℝ) ^ (5 * Nat.size n) ≤ 1 / (n:ℝ) ^ 5 := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have h2s : (n:ℝ) ≤ 2 ^ Nat.size n := by exact_mod_cast (Nat.lt_size_self n).le
  have e : (1/2 : ℝ) ^ (5 * Nat.size n) = 1 / ((2:ℝ) ^ Nat.size n) ^ 5 := by
    rw [one_div_pow, ← pow_mul, mul_comm]
  rw [e, one_div_le_one_div (by positivity) (by positivity)]
  exact pow_le_pow_left₀ hnpos.le h2s 5

lemma width_le (n : ℕ) (hn : 1 ≤ n) :
    (thrRad n : ℝ) / 2 ^ thrSteps n ≤ 1 / (2 * (n:ℝ) ^ 3) := by
  set s := Nat.size n with hsdef
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hTn : (thrRad n : ℝ) ≤ 2 ^ thrRad n := by exact_mod_cast Nat.lt_two_pow_self.le
  have hsteps : (2:ℝ) ^ thrSteps n = 2 ^ thrRad n * ((2 ^ s) ^ 3 * 2 ^ (5 * s + 8)) := by
    simp only [thrSteps, ← hsdef]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have h2s : (n:ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_size_self n).le
  have hA : (n:ℝ) ^ 3 ≤ (2 ^ s) ^ 3 := pow_le_pow_left₀ hnpos.le h2s 3
  have hB : (2:ℝ) ≤ 2 ^ (5 * s + 8) := le_self_pow₀ (by norm_num) (by omega)
  have hC : 2 * (n:ℝ) ^ 3 ≤ (2 ^ s) ^ 3 * 2 ^ (5 * s + 8) := by
    have := mul_le_mul hA hB (by norm_num) (by positivity)
    linarith
  rw [hsteps, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul hTn hC (by positivity) (by positivity)

lemma delta_low (n : ℕ) (hn : 1 ≤ n) (K τ : ℝ) (hK : 1/4 ≤ K) (hτ : 1 / (n:ℝ) ≤ τ ^ 2) :
    (1/2 : ℝ) ^ (5 * Nat.size n) / 32 < K * (1 / (2 * (n:ℝ) ^ 3)) * (τ ^ 2 / 3) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hu := u_le n hn
  have a1 : (1/2 : ℝ) ^ (5 * Nat.size n) / 32 ≤ 1 / (32 * (n:ℝ) ^ 5) := by
    rw [show 1 / (32 * (n:ℝ) ^ 5) = (1 / (n:ℝ) ^ 5) / 32 by field_simp]
    linarith
  have a2 : (1/4) * (1 / (2 * (n:ℝ) ^ 3)) * ((1 / (n:ℝ)) / 3) ≤ K * (1 / (2 * (n:ℝ) ^ 3)) * (τ ^ 2 / 3) := by
    gcongr
  have e : (1/4) * (1 / (2 * (n:ℝ) ^ 3)) * ((1 / (n:ℝ)) / 3) = 1 / (24 * (n:ℝ) ^ 4) := by
    field_simp; ring
  have a3 : 1 / (32 * (n:ℝ) ^ 5) < 1 / (24 * (n:ℝ) ^ 4) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    have : (n:ℝ) ^ 4 ≤ (n:ℝ) ^ 5 := pow_le_pow_right₀ hn1 (by norm_num)
    have h4 : (0:ℝ) < (n:ℝ) ^ 4 := by positivity
    linarith
  linarith

lemma exp_at_t (t τ : ℝ) (hτ : τ < 1/2) (hft : PhiTail t = τ) : τ ≤ exp (-(t ^ 2) / 2) := by
  rcases le_or_gt 1 t with h1 | h1
  · rw [← hft, PhiTail_eq, ← Phi_neg]; exact Phi_neg_le_exp h1
  · rcases le_or_gt 0 t with h0 | h0
    · have : exp (-(1/2)) ≤ exp (-(t ^ 2) / 2) := exp_le_exp.2 (by nlinarith)
      linarith [exp_neg_half_ge]
    · -- t < 0 : PhiTail t > 1/2
      have : Phi t < Phi 0 := strictMono_Phi h0
      rw [Phi_zero] at this
      rw [← hft, PhiTail_eq] at hτ; linarith

lemma exp_at_te (t τ ε : ℝ) (hτ0 : 0 ≤ τ) (hε1 : ε ≤ 1) (hε0 : 0 ≤ ε)
    (h : τ ≤ exp (-(t ^ 2) / 2)) : τ ^ 2 / 3 ≤ exp (-((t + ε) ^ 2) / 2) := by
  have h1 : exp (-1) * exp (-(t ^ 2) / 2) ^ 2 ≤ exp (-((t + ε) ^ 2) / 2) := by
    rw [← exp_nat_mul, ← exp_add]; apply exp_le_exp.2; push_cast
    nlinarith [sq_nonneg (t - ε)]
  have h2 : τ ^ 2 ≤ exp (-(t ^ 2) / 2) ^ 2 := pow_le_pow_left₀ hτ0 h 2
  have h3 := exp_neg_one_ge
  have h4 : (1/3) * τ ^ 2 ≤ exp (-1) * exp (-(t ^ 2) / 2) ^ 2 :=
    mul_le_mul h3 h2 (by positivity) (exp_pos _).le
  linarith

lemma claimA (c : ℚ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) (hs : 9 ≤ Nat.size n)
    (t ε : ℝ) (htpos : 0 < t) (hε0 : 0 < ε)
    (hft : PhiTail t = (n:ℝ) ^ (-1/(5+3*(c:ℝ))))
    (hδ : (1/2 : ℝ) ^ (5 * Nat.size n) / 32 <
      (√(2 * π))⁻¹ * ε * (((n:ℝ) ^ (-1/(5+3*(c:ℝ)))) ^ 2 / 3))
    (hexp : ((n:ℝ) ^ (-1/(5+3*(c:ℝ)))) ^ 2 / 3 ≤ exp (-((t + ε) ^ 2) / 2))
    (lo : ℚ) (h1 : 0 ≤ (lo:ℝ)) (hT : (lo:ℝ) ≤ thrRad n)
    (h4 : lo = 0 ∨ thrTest c n lo = true) : (lo:ℝ) ≤ t + ε := by
  by_contra hA
  have hA' : t + ε < lo := lt_of_not_ge hA
  have hlo0 : lo ≠ 0 := by
    intro h; rw [h] at hA'; push_cast at hA'; linarith
  have htest := h4.resolve_left hlo0
  rw [thrTest_iff c hc n hn] at htest
  have herr := approx_err n hs lo h1 hT
  have hab := (abs_le.1 herr).2
  have hmono := PhiTail_anti hA'.le
  have hsl := slope t (t + ε) htpos.le (by linarith)
  have hK : (0:ℝ) ≤ (√(2 * π))⁻¹ := by positivity
  have : (√(2 * π))⁻¹ * ε * (((n:ℝ) ^ (-1/(5+3*(c:ℝ)))) ^ 2 / 3) ≤
      (√(2 * π))⁻¹ * (t + ε - t) * exp (-((t + ε) ^ 2) / 2) := by
    rw [show t + ε - t = ε by ring, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hε0.le) hK
  rw [hft] at hsl
  linarith

lemma claimB (c : ℚ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) (hs : 9 ≤ Nat.size n)
    (t ε : ℝ) (hε0 : 0 < ε) (htT : t ≤ thrRad n)
    (hft : PhiTail t = (n:ℝ) ^ (-1/(5+3*(c:ℝ))))
    (hδ : (1/2 : ℝ) ^ (5 * Nat.size n) / 32 <
      (√(2 * π))⁻¹ * ε * (n:ℝ) ^ (-1/(5+3*(c:ℝ))))
    (hexp : (n:ℝ) ^ (-1/(5+3*(c:ℝ))) ≤ exp (-(t ^ 2) / 2))
    (hi : ℚ) (h0 : 0 ≤ (hi:ℝ)) (hT : (hi:ℝ) ≤ thrRad n)
    (h5 : hi = (thrRad n : ℚ) ∨ thrTest c n hi = false) : t ≤ (hi:ℝ) + ε := by
  by_contra hB
  have hB' : (hi:ℝ) + ε < t := lt_of_not_ge hB
  have hhiT : hi ≠ (thrRad n : ℚ) := by
    intro h; rw [h] at hB'; push_cast at hB'; linarith
  have htest := h5.resolve_left hhiT
  have hnot : ¬ ((n:ℝ) ^ (-1/(5+3*(c:ℝ))) ≤ ((tailApprox n hi : ℚ) : ℝ)) := by
    rw [← thrTest_iff c hc n hn, htest]; simp
  have hnot' := lt_of_not_ge hnot
  have herr := approx_err n hs hi h0 hT
  have hab := (abs_le.1 herr).1
  have hmono := PhiTail_anti (show (hi:ℝ) ≤ t - ε by linarith)
  have hsl := slope (t - ε) t (by linarith) (by linarith)
  have hK : (0:ℝ) ≤ (√(2 * π))⁻¹ := by positivity
  have : (√(2 * π))⁻¹ * ε * (n:ℝ) ^ (-1/(5+3*(c:ℝ))) ≤
      (√(2 * π))⁻¹ * (t - (t - ε)) * exp (-(t ^ 2) / 2) := by
    rw [show t - (t - ε) = ε by ring, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hε0.le) hK
  rw [hft] at hsl
  linarith

lemma main (c : ℚ) (hc : 0 < c) (n : ℕ) (hn : 256 ≤ n) (hnE : 2 ^ thrExp c + 1 ≤ n) :
    ∃ t : ℝ, 0 < t ∧ PhiTail t = (n : ℝ)^(-1/(5+3*(c:ℝ))) ∧
      |((thresh c n : ℚ) : ℝ) - t| ≤ 1 / (n : ℝ)^3 := by
  have hs : 9 ≤ Nat.size n := size_ge n hn
  have hn1' : 1 ≤ n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn1'
  have hnpos : (0:ℝ) < n := by linarith
  have hτhalf := tau_lt_half c hc n hnE
  have hτsq := inv_le_tau_sq c hc n hn1'
  set τ : ℝ := (n:ℝ) ^ (-1/(5+3*(c:ℝ))) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hnpos _
  have hτ1 : 1 / (n:ℝ) ≤ τ := by nlinarith
  have hu5 := u_le n hn1'
  have hT0 : (0:ℝ) < (thrRad n : ℝ) := by exact_mod_cast (show 0 < thrRad n by simp [thrRad])
  have hf0 : PhiTail 0 = 1/2 := by rw [PhiTail_eq, Phi_zero]; norm_num
  have hfT : PhiTail (thrRad n : ℝ) ≤ (1/2 : ℝ) ^ (5 * Nat.size n + 10) := by
    rw [PhiTail_eq, ← Phi_neg]; exact tail_T n hs
  have hn5 : 1 / (n:ℝ) ^ 5 ≤ 1 / (n:ℝ) := by
    rw [one_div_le_one_div (by positivity) hnpos]; exact le_self_pow₀ hn1 (by norm_num)
  have hpow : (1/2 : ℝ) ^ (5 * Nat.size n + 10) ≤ (1/2 : ℝ) ^ (5 * Nat.size n) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hfTτ : PhiTail (thrRad n : ℝ) ≤ τ := by linarith
  obtain ⟨t, ⟨ht0, htT⟩, hft⟩ := intermediate_value_Icc' hT0.le continuous_PhiTail.continuousOn
    (show τ ∈ Set.Icc (PhiTail (thrRad n : ℝ)) (PhiTail 0) from ⟨hfTτ, by linarith⟩)
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hft; linarith
  refine ⟨t, htpos, hft, ?_⟩
  have hexpt := exp_at_t t τ hτhalf hft
  set ε : ℝ := 1 / (2 * (n:ℝ) ^ 3) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : (1:ℝ) ≤ (n:ℝ) ^ 3 := one_le_pow₀ hn1
    rw [hε, div_le_one (by positivity)]; linarith
  have hexpte := exp_at_te t τ ε hτ0.le hε1 hε0.le hexpt
  obtain ⟨hK1, hK2⟩ := K_bounds
  have hδlow := delta_low n hn1' _ τ hK1 hτsq
  rw [← hε] at hδlow
  have hδup : (1/2 : ℝ) ^ (5 * Nat.size n) / 32 < (√(2 * π))⁻¹ * ε * τ := by
    have h1 : τ ^ 2 / 3 ≤ τ := by nlinarith
    have : (√(2 * π))⁻¹ * ε * (τ ^ 2 / 3) ≤ (√(2 * π))⁻¹ * ε * τ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := bisect_inv c n (thrSteps n)
  have hTq : ((thrRad n : ℚ) : ℝ) = (thrRad n : ℝ) := by push_cast; rfl
  have h1' : (0:ℝ) ≤ ((thrBisect c n (thrSteps n)).1 : ℝ) := by exact_mod_cast h1
  have h2' : ((thrBisect c n (thrSteps n)).2 : ℝ) ≤ thrRad n := by rw [← hTq]; exact_mod_cast h2
  have hw : ((thrBisect c n (thrSteps n)).2 : ℝ) - ((thrBisect c n (thrSteps n)).1 : ℝ) =
      (thrRad n : ℝ) / 2 ^ thrSteps n := by
    rw [← hTq]; exact_mod_cast h3
  have hwpos : 0 ≤ (thrRad n : ℝ) / 2 ^ thrSteps n := by positivity
  have hwb := width_le n hn1'
  rw [← hε] at hwb
  have hA := claimA c hc n hn1' hs t ε htpos hε0 hft hδlow hexpte _ h1' (by linarith) h4
  have hB := claimB c hc n hn1' hs t ε hε0 htT hft hδup hexpt _ (by linarith) h2' h5
  have hthr : thresh c n = (thrBisect c n (thrSteps n)).1 := rfl
  rw [hthr, abs_le]
  have hn3 : 1 / (n:ℝ) ^ 3 = 2 * ε := by rw [hε]; field_simp
  rw [hn3]
  constructor <;> linarith
end T15H
end T15HAux

open RecGaussColoring.Main RecGaussColoring.Main.T15 in
theorem solution (c : ℚ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ t : ℝ, 0 < t ∧
      PhiTail t = (n : ℝ)^(-1/(5+3*(c:ℝ))) ∧
      |((thresh c n : ℚ) : ℝ) - t| ≤ 1 / (n : ℝ)^3 := by
  refine ⟨max 256 (2 ^ thrExp c + 1), fun n hn => ?_⟩
  exact T15H.main c hc n (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)
