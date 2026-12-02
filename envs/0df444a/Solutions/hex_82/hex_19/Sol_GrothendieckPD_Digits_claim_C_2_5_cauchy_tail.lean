-- Prove2me | solution 1 for GrothendieckPD.Digits.claim_C_2_5_cauchy_tail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T16:10:42.031409+00:00
-- url     : https://prove2.me/submissions/7418cceb-0b16-4d77-9478-ccf8f1c195d4

import Mathlib
import Definitions.hex_a2.hex_5e.Def_GrothendieckPD_Digits_RoundingScheme

open MeasureTheory ProbabilityTheory GrothendieckPD.Digits
open scoped BigOperators

namespace ClaimC25Cauchy

noncomputable abbrev gamma1 : Measure ℝ := gaussianReal 0 1

lemma integral_gamma1 (f : ℝ → ℝ) :
    ∫ x, f x ∂gamma1 = ∫ x, gaussianPDFReal 0 1 x * f x := by
  simpa [gamma1, smul_eq_mul] using
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (hv := by norm_num) (f := f)

lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  unfold gaussianPDFReal
  simp [neg_div]

lemma derivative_hermite (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero =>
    simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), ih]
    simp only [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add, ih]
    rw [Polynomial.hermite_succ n]
    push_cast
    ring

lemma hermite_eval_neg (n : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (Polynomial.hermite n) =
      (-1 : ℝ) ^ n * Polynomial.aeval x (Polynomial.hermite n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Polynomial.hermite_zero]
    | 1 => simp
    | m + 2 =>
      rw [Polynomial.hermite_succ (m + 1), derivative_hermite]
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

lemma hermite_even_zero (k : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) =
      (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
  induction k with
  | zero => simp [Polynomial.hermite_zero]
  | succ k ih =>
    have hstep : Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k + 2)) =
        -((2 * k + 1 : ℕ) : ℝ) * Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) := by
      rw [Polynomial.hermite_succ (2 * k + 1), derivative_hermite]
      simp only [map_sub, map_mul, Polynomial.aeval_X, zero_mul, zero_sub, map_natCast, neg_mul]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hstep, ih]
    have hfac1 : ((2 * k + 2).factorial : ℝ) =
        (2 * k + 2 : ℝ) * (2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac1, hfac2, pow_succ, pow_succ]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    field_simp

lemma hasDerivAt_hermite_exp (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y => -Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
      (Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun y => Polynomial.aeval y (Polynomial.hermite n))
      (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) x := by
    have := Polynomial.hasDerivAt_aeval (Polynomial.hermite n) x
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this
  have h2 : HasDerivAt (fun y => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h := ((hasDerivAt_pow 2 x).div_const 2).fun_neg
      have hval : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = -x := by push_cast; ring
      rwa [hval] at h
    simpa [mul_comm] using hpoly.exp
  have hval : -(Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) * Real.exp (-(x ^ 2 / 2)) +
      -(Polynomial.aeval x (Polynomial.hermite n)) * (-x * Real.exp (-(x ^ 2 / 2))) =
      Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)) := by
    rw [Polynomial.hermite_succ]
    simp only [map_sub, map_mul, Polynomial.aeval_X]
    ring
  rw [← hval]
  exact h1.fun_neg.fun_mul h2

lemma integrable_pow_mul_exp_neg_sq (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine h.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.mp hx), Real.rpow_natCast]
  have hIic : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Iic 0) := by
    have hneg : IntegrableOn (fun x : ℝ => |-x| ^ k * Real.exp (-a * (-x) ^ 2)) (Set.Ici 0) := by
      have h1 : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Ici
      simp [abs_neg]
    have hcomp := hneg.comp_neg
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by ext x; simp
    simpa [hpre] using hcomp
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

lemma integrable_poly_mul_exp (p : Polynomial ℝ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-a * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_add, add_mul]
  | monomial n c =>
    have h1 : Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) :=
      integrable_pow_mul_exp_neg_sq a ha n
    refine (h1.const_mul |c|).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Polynomial.continuous _).mul (by fun_prop)).aestronglyMeasurable
    · simp only [Polynomial.eval_monomial, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      ring_nf
      exact le_rfl

lemma integrable_hermite_exp (n : ℕ) :
    Integrable (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))) := by
  have h := integrable_poly_mul_exp ((Polynomial.hermite n).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]

lemma integrable_hermite_gamma1 (n : ℕ) :
    Integrable (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n)) gamma1 := by
  rw [show gamma1 = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 (by norm_num)]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have h := (integrable_hermite_exp n).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [gaussianPDF_def, gaussianPDFReal_std,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))]
  ring

lemma integrable_psi_gamma1 (n : ℕ) : Integrable (fun x : ℝ => psi n x) gamma1 := by
  unfold psi
  exact (integrable_hermite_gamma1 n).div_const _

lemma tendsto_hermite_exp_atTop (n : ℕ) :
    Filter.Tendsto
      (fun x : ℝ => -Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2)))
      Filter.atTop (nhds 0) := by
  have hint : Integrable (fun x : ℝ => -Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))) :=
    (integrable_hermite_exp n).neg.congr (ae_of_all _ fun x => by simp [Pi.neg_apply])
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => hasDerivAt_hermite_exp n x)
    (integrable_hermite_exp (n + 1)).integrableOn
    hint.integrableOn

lemma integral_hermite_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [integral_gamma1]
  have hint : Integrable (fun x : ℝ => -Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) :=
    (integrable_hermite_exp k).neg.congr (ae_of_all _ fun x => by simp [Pi.neg_apply])
  have h0 : ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_hermite_exp k) (integrable_hermite_exp (k + 1)) hint
  calc
    ∫ x, gaussianPDFReal 0 1 x * Polynomial.aeval x (Polynomial.hermite (k + 1))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← integral_const_mul]
          congr 1; ext x; rw [gaussianPDFReal_std]; ring
    _ = 0 := by rw [h0, mul_zero]

lemma integral_psi_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∫ x, psi n x ∂gamma1 = 0 := by
  unfold psi
  rw [integral_div, integral_hermite_eq_zero n hn, zero_div]

lemma integral_poly_mul_hermite_succ (p : Polynomial ℝ) (k : ℕ) :
    ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) ∂gamma1 =
      ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) ∂gamma1 := by
  rw [integral_gamma1, integral_gamma1]
  suffices h : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
      (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
      Real.exp (-(x ^ 2 / 2)) = 0 by
    have h1 : Integrable (fun x => p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have h2 : Integrable (fun x => (Polynomial.derivative p).eval x *
        Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have hsub : ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2)) =
        ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) *
        Real.exp (-(x ^ 2 / 2)) := by
      have h' := integral_sub h1 h2
      have h'' : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) = 0 := by
        simpa [sub_mul] using h
      linarith
    calc
      ∫ x, gaussianPDFReal 0 1 x * (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)) := by
            rw [hsub]
      _ = ∫ x, gaussianPDFReal 0 1 x * ((Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => p.eval x * (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)))) ?_ ?_ ?_
  · intro x
    have hA : HasDerivAt (fun y => p.eval y) ((Polynomial.derivative p).eval x) x := p.hasDerivAt x
    have hB := hasDerivAt_hermite_exp k x
    have hval : (Polynomial.derivative p).eval x *
        (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) +
        p.eval x * (Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2))) =
        (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
          Real.exp (-(x ^ 2 / 2)) := by ring
    rw [← hval]
    exact hA.fun_mul hB
  · have := integrable_poly_mul_exp
      (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ) -
        Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      div_eq_mul_inv, mul_comm]
  · have := (integrable_poly_mul_exp
      (p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)).neg
    refine this.congr (ae_of_all _ fun x => ?_)
    have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
    simp only [Pi.neg_apply, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      hmap, neg_mul, mul_neg]
    ring_nf

lemma integral_hermite_mul_hermite (m n : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite m) *
      Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 =
      if m = n then (m.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    simp only [Polynomial.hermite_zero, map_one, mul_one]
    cases m with
    | zero => simp [Polynomial.hermite_zero, gamma1]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact integral_hermite_eq_zero (m + 1) (by omega)
  | succ n ih =>
    have hstep := integral_poly_mul_hermite_succ ((Polynomial.hermite m).map (Int.castRingHom ℝ)) n
    have hcast : ∀ (r : ℕ) (x : ℝ), ((Polynomial.hermite r).map (Int.castRingHom ℝ)).eval x =
        Polynomial.aeval x (Polynomial.hermite r) := fun r x => by
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    simp_rw [hcast m] at hstep
    rw [hstep]
    cases m with
    | zero =>
      simp [Polynomial.hermite_zero]
    | succ m =>
      have hder : Polynomial.derivative ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)) =
          Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.derivative_map, derivative_hermite, Polynomial.map_mul, Polynomial.map_natCast,
          Polynomial.C_eq_natCast]
      rw [hder]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, hcast m, mul_assoc]
      rw [integral_const_mul, ih m]
      by_cases hmn : m = n
      · subst hmn
        simp [Nat.factorial_succ]
      · simp [hmn]

lemma integral_psi_mul_psi (m n : ℕ) :
    ∫ x, psi m x * psi n x ∂gamma1 = if m = n then 1 else 0 := by
  unfold psi
  have h : (fun x => Polynomial.aeval x (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ) *
      (Polynomial.aeval x (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ))) =
      fun x => (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite m) * Polynomial.aeval x (Polynomial.hermite n)) := by
    ext x; ring
  rw [h, integral_const_mul, integral_hermite_mul_hermite]
  split_ifs with hmn
  · subst hmn
    rw [Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · simp

lemma measurable_sgn : Measurable sgn :=
  Measurable.ite (measurableSet_Ici) measurable_const measurable_const

lemma sgn_abs_eq_one (x : ℝ) : |sgn x| = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_sq (x : ℝ) : sgn x ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma integrable_sgn_mul_hermite (n : ℕ) :
    Integrable (fun x => sgn x * Polynomial.aeval x (Polynomial.hermite n)) gamma1 := by
  refine (integrable_hermite_gamma1 n).norm.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (measurable_sgn.mul (Polynomial.continuous_aeval _).measurable).aestronglyMeasurable
  · simp [Real.norm_eq_abs, sgn_abs_eq_one]

lemma integral_sgn_psi_even (k : ℕ) :
    ∫ x, sgn x * psi (2 * k) x ∂gamma1 = 0 := by
  have hneg : ∫ x, sgn (-x) * psi (2 * k) (-x) ∂gamma1 =
      ∫ x, sgn x * psi (2 * k) x ∂gamma1 := by
    have hmap : gamma1.map (fun x : ℝ => -x) = gamma1 := by
      simpa [gamma1] using gaussianReal_map_neg (μ := 0) (v := 1)
    have hm : AEStronglyMeasurable (fun x => sgn x * psi (2 * k) x) (gamma1.map (fun x : ℝ => -x)) := by
      rw [hmap]
      exact (measurable_sgn.mul ((Polynomial.continuous_aeval _).measurable.div_const _)).aestronglyMeasurable
    have h := integral_map (measurable_neg.aemeasurable) hm
    rw [hmap] at h
    exact h.symm
  have hae : ∀ᵐ x ∂gamma1, sgn (-x) * psi (2 * k) (-x) = -(sgn x * psi (2 * k) x) := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae gamma1 := by
      rw [mem_ae_iff, compl_compl]
      have : NullSingletonClass gamma1 := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
      exact measure_singleton 0
    filter_upwards [h0] with x hx
    have hne : x ≠ 0 := hx
    have hsgn : sgn (-x) = -sgn x := by
      unfold sgn
      by_cases hpos : 0 ≤ x
      · have hgt : 0 < x := lt_of_le_of_ne hpos (Ne.symm hne)
        simp [hpos, show ¬ (0 ≤ -x) by linarith]
      · simp [hpos, show 0 ≤ -x by linarith]
    have hpsi : psi (2 * k) (-x) = psi (2 * k) x := by
      unfold psi
      rw [hermite_eval_neg, Even.neg_one_pow (even_two_mul k), one_mul]
    rw [hsgn, hpsi, neg_mul]
  rw [integral_congr_ae hae, integral_neg] at hneg
  linarith

lemma integral_sgn_psi_odd_sq (k : ℕ) :
    (∫ x, sgn x * psi (2 * k + 1) x ∂gamma1) ^ 2 =
      (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) := by
  have hint_exp : Integrable (fun x : ℝ => sgn x * Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) *
      Real.exp (-(x ^ 2 / 2))) := by
    refine (integrable_hermite_exp (2 * k + 1)).norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((measurable_sgn.mul (Polynomial.continuous_aeval _).measurable).mul
        (by fun_prop)).aestronglyMeasurable
    · simp [Real.norm_eq_abs, sgn_abs_eq_one, abs_of_pos (Real.exp_pos _)]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ),
      Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) * Real.exp (-(x ^ 2 / 2)) =
      Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (f := fun y => -Polynomial.aeval y (Polynomial.hermite (2 * k)) * Real.exp (-(y ^ 2 / 2)))
      (f' := fun y => Polynomial.aeval y (Polynomial.hermite (2 * k + 1)) * Real.exp (-(y ^ 2 / 2)))
      (m := 0)
      (fun x _ => hasDerivAt_hermite_exp (2 * k) x)
      (integrable_hermite_exp (2 * k + 1)).integrableOn
      (tendsto_hermite_exp_atTop (2 * k))
    simpa using h
  have hsplit : ∫ x, sgn x * Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) * Real.exp (-(x ^ 2 / 2)) =
      2 * Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_exp.integrableOn hint_exp.integrableOn]
    have hpos : ∫ x in Set.Ioi (0 : ℝ),
        sgn x * Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) * Real.exp (-(x ^ 2 / 2)) =
        Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) := by
      rw [← hIoi]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have : sgn x = 1 := by unfold sgn; simp [le_of_lt (Set.mem_Ioi.mp hx)]
      rw [this, one_mul]
    have hneg : ∫ x in Set.Iic (0 : ℝ),
        sgn x * Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) * Real.exp (-(x ^ 2 / 2)) =
        Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) := by
      rw [← hIoi]
      have hchg : ∫ x in Set.Iic (0 : ℝ),
          sgn x * Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) * Real.exp (-(x ^ 2 / 2)) =
          ∫ x in Set.Ioi (0 : ℝ),
          sgn (-x) * Polynomial.aeval (-x) (Polynomial.hermite (2 * k + 1)) * Real.exp (-((-x) ^ 2 / 2)) := by
        have := integral_comp_neg_Ioi (0 : ℝ)
          (f := fun x => sgn x * Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) * Real.exp (-(x ^ 2 / 2)))
        simpa [neg_zero] using this.symm
      rw [hchg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hsgn : sgn (-x) = -1 := by unfold sgn; simp [show ¬ (0 ≤ -x) by linarith [Set.mem_Ioi.mp hx]]
      rw [hsgn, hermite_eval_neg, Odd.neg_one_pow (odd_two_mul_add_one k)]
      ring
    linarith
  have hmain : ∫ x, sgn x * psi (2 * k + 1) x ∂gamma1 =
      (Real.sqrt (2 * Real.pi) * Real.sqrt (((2 * k + 1).factorial : ℝ)))⁻¹ *
        (2 * Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k))) := by
    rw [integral_gamma1]
    unfold psi
    calc
      ∫ x, gaussianPDFReal 0 1 x *
          (sgn x * (Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) /
            Real.sqrt ((2 * k + 1).factorial : ℝ)))
          = (Real.sqrt (2 * Real.pi) * Real.sqrt ((2 * k + 1).factorial : ℝ))⁻¹ *
              ∫ x, sgn x * Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) *
                Real.exp (-(x ^ 2 / 2)) := by
            rw [← integral_const_mul]
            congr 1; ext x; rw [gaussianPDFReal_std]; ring
      _ = _ := by rw [hsplit]
  rw [hmain, mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), mul_pow, hermite_even_zero]
  have hchoose : (Nat.choose (2 * k) k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
      ((2 * k).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at this
    exact_mod_cast this
  have hfac : ((2 * k + 1).factorial : ℝ) = (2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2k : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  have h2pow : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hfac]
  field_simp
  rw [hneg1, mul_one, h2pow]
  nlinarith [hchoose]

/-- Bessel's inequality for the odd Hermite functions against `sgn`:
`(2 / π) * ∑_{k < N} C(2k, k) / (4^k * (2k + 1)) ≤ 1`. -/
lemma bessel_arcsin_sum_le_one (N : ℕ) :
    (2 / Real.pi) * ∑ k ∈ Finset.range N,
      ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) ≤ 1 := by
  set c : ℕ → ℝ := fun k => ∫ x, sgn x * psi (2 * k + 1) x ∂gamma1
  have hsum : (2 / Real.pi) * ∑ k ∈ Finset.range N,
      ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) =
      ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => (integral_sgn_psi_odd_sq k).symm
  rw [hsum]
  let g : ℝ → ℝ := fun x => sgn x - ∑ k ∈ Finset.range N, c k * psi (2 * k + 1) x
  have hnonneg : 0 ≤ ∫ x, (g x) ^ 2 ∂gamma1 :=
    integral_nonneg fun x => sq_nonneg _
  have hint_sgn2 : Integrable (fun x => (sgn x) ^ 2) gamma1 := by
    simp_rw [sgn_sq]; exact integrable_const 1
  have hint_cross : ∀ k, Integrable (fun x => c k * (sgn x * psi (2 * k + 1) x)) gamma1 := fun k => by
    unfold psi
    simpa [mul_div_assoc] using ((integrable_sgn_mul_hermite (2 * k + 1)).div_const _).const_mul (c k)
  have hint_psi2 : ∀ k j, Integrable (fun x => c k * c j * (psi (2 * k + 1) x * psi (2 * j + 1) x)) gamma1 := fun k j => by
    have hp : Integrable (fun x => Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) *
        Polynomial.aeval x (Polynomial.hermite (2 * j + 1))) gamma1 := by
      rw [show gamma1 = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 (by norm_num)]
      rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
      have h := (integrable_poly_mul_exp
        ((Polynomial.hermite (2 * k + 1)).map (Int.castRingHom ℝ) *
         (Polynomial.hermite (2 * j + 1)).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)).const_mul
        (Real.sqrt (2 * Real.pi))⁻¹
      refine h.congr (ae_of_all _ fun x => ?_)
      simp only [gaussianPDF_def, gaussianPDFReal_std, Polynomial.eval_mul, Polynomial.aeval_def,
        Polynomial.eval_map,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))]
      have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
      rw [hmap]
      ring_nf
    unfold psi
    have : (fun x => c k * c j * (Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) /
        Real.sqrt ((2 * k + 1).factorial : ℝ) *
        (Polynomial.aeval x (Polynomial.hermite (2 * j + 1)) /
          Real.sqrt ((2 * j + 1).factorial : ℝ)))) =
        fun x => (c k * c j / (Real.sqrt ((2 * k + 1).factorial : ℝ) *
          Real.sqrt ((2 * j + 1).factorial : ℝ))) *
          (Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) *
            Polynomial.aeval x (Polynomial.hermite (2 * j + 1))) := by ext x; ring
    rw [this]
    exact hp.const_mul _
  have hexpand : ∀ x, (g x) ^ 2 = (sgn x) ^ 2 -
      2 * (∑ k ∈ Finset.range N, c k * (sgn x * psi (2 * k + 1) x)) +
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        c k * c j * (psi (2 * k + 1) x * psi (2 * j + 1) x) := by
    intro x
    dsimp only [g]
    rw [sub_sq]
    congr 1
    · congr 1
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hI1 : Integrable (fun x => 2 * ∑ k ∈ Finset.range N, c k * (sgn x * psi (2 * k + 1) x)) gamma1 :=
    (integrable_finsetSum _ fun k _ => hint_cross k).const_mul 2
  have hI2 : Integrable (fun x => ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
      c k * c j * (psi (2 * k + 1) x * psi (2 * j + 1) x)) gamma1 :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_psi2 k j
  have hI01 : Integrable (fun x => (sgn x) ^ 2 - 2 * ∑ k ∈ Finset.range N, c k * (sgn x * psi (2 * k + 1) x)) gamma1 :=
    hint_sgn2.sub hI1
  simp_rw [hexpand] at hnonneg
  rw [integral_add hI01 hI2, integral_sub hint_sgn2 hI1] at hnonneg
  have hA : ∫ x, (sgn x) ^ 2 ∂gamma1 = 1 := by simp_rw [sgn_sq]; simp [gamma1]
  have hB : ∫ x, 2 * ∑ k ∈ Finset.range N, c k * (sgn x * psi (2 * k + 1) x) ∂gamma1 =
      2 * ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hint_cross k]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, sq]
  have hC : ∫ x, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
      c k * c j * (psi (2 * k + 1) x * psi (2 * j + 1) x) ∂gamma1 =
      ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_psi2 k j]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun j _ => hint_psi2 k j]
    have : ∀ j ∈ Finset.range N,
        ∫ x, c k * c j * (psi (2 * k + 1) x * psi (2 * j + 1) x) ∂gamma1 =
        if k = j then (c k) ^ 2 else 0 := by
      intro j _
      rw [integral_const_mul, integral_psi_mul_psi]
      split_ifs with h1 h2
      · subst h2; ring
      · omega
      · omega
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos hk]
  linarith

/-- Key 1D shift-derivative identity: differentiating `s ↦ E[F(Y + s) He_k(Y)]` raises `k` to `k + 1`. -/
lemma hasDerivAt_integral_shift (F : ℝ → ℝ) (hFm : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ x, |F x| ≤ M) (k : ℕ) (s₀ : ℝ) :
    HasDerivAt
      (fun s => ∫ y, F (y + s) * Polynomial.aeval y (Polynomial.hermite k) ∂gamma1)
      (∫ y, F (y + s₀) * Polynomial.aeval y (Polynomial.hermite (k + 1)) ∂gamma1) s₀ := by
  have hrew : ∀ s, (∫ y, F (y + s) * Polynomial.aeval y (Polynomial.hermite k) ∂gamma1) =
      ∫ z, F z * (Polynomial.aeval (z - s) (Polynomial.hermite k) * gaussianPDFReal 0 1 (z - s)) := by
    intro s
    rw [integral_gamma1]
    have := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun z => F z * (Polynomial.aeval (z - s) (Polynomial.hermite k) * gaussianPDFReal 0 1 (z - s))) s
    rw [← this]
    congr 1; ext y; simp only [add_sub_cancel_right]; ring
  simp_rw [hrew]
  let P : Polynomial ℝ := (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ)
  set C : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hPbound : ∀ u : ℝ, |Polynomial.aeval u (Polynomial.hermite (k + 1))| ≤
      C * (1 + |u|) ^ P.natDegree := by
    intro u
    have hev : Polynomial.aeval u (Polynomial.hermite (k + 1)) = P.eval u := by
      simp [P, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hev, Polynomial.eval_eq_sum_range]
    calc
      |∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * u ^ j|
          ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * u ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (1 + |u|) ^ P.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hj' : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          |u| ^ j ≤ (1 + |u|) ^ j := pow_le_pow_left₀ (abs_nonneg _) (by linarith) j
          _ ≤ (1 + |u|) ^ P.natDegree := pow_le_pow_right₀ (by linarith [abs_nonneg u]) hj'
      _ = C * (1 + |u|) ^ P.natDegree := by rw [← Finset.sum_mul]
  set R : ℝ := |s₀| + 1
  have hR : 0 ≤ R := by positivity
  let bound : ℝ → ℝ := fun z =>
    M * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (R ^ 2 / 2)) *
      (C * (1 + R + |z|) ^ P.natDegree * Real.exp (-(z ^ 2 / 4)))
  have hbound_int : Integrable bound := by
    have hpoly : Integrable (fun z : ℝ => (1 + R + |z|) ^ P.natDegree * Real.exp (-(1 / 4) * z ^ 2)) := by
      have hexp : ∀ z : ℝ, (1 + R + |z|) ^ P.natDegree =
          ∑ j ∈ Finset.range (P.natDegree + 1),
            ((Nat.choose P.natDegree j : ℝ) * (1 + R) ^ (P.natDegree - j)) * |z| ^ j := by
        intro z
        rw [add_comm (1 + R) |z|, add_pow]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp, Finset.sum_mul]
      refine integrable_finsetSum _ fun j _ => ?_
      simpa [mul_assoc] using (integrable_pow_mul_exp_neg_sq (1 / 4) (by norm_num) j).const_mul
        ((Nat.choose P.natDegree j : ℝ) * (1 + R) ^ (P.natDegree - j))
    have hconst : bound = fun z => (M * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (R ^ 2 / 2)) * C) *
        ((1 + R + |z|) ^ P.natDegree * Real.exp (-(1 / 4) * z ^ 2)) := by
      ext z; dsimp only [bound]; ring_nf
    rw [hconst]
    exact hpoly.const_mul _
  have hpdf_meas : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal 0 1
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ 1)
    (F := fun s z => F z * (Polynomial.aeval (z - s) (Polynomial.hermite k) * gaussianPDFReal 0 1 (z - s)))
    (F' := fun s z => F z * (Polynomial.aeval (z - s) (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 (z - s)))
    (bound := bound)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall fun s => by
      exact (hFm.mul (((Polynomial.continuous_aeval _).measurable.comp (measurable_id.sub_const s)).mul
        (hpdf_meas.comp (measurable_id.sub_const s)))).aestronglyMeasurable)
    (by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) s₀
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.addRight s₀).measurableEmbedding]
      simp only [Function.comp_def, add_sub_cancel_right]
      refine ((integrable_hermite_exp k).const_mul (M * (Real.sqrt (2 * Real.pi))⁻¹)).norm.mono' ?_ (ae_of_all _ fun y => ?_)
      · exact ((hFm.comp (measurable_id.add_const s₀)).mul ((Polynomial.continuous_aeval _).measurable.mul
          hpdf_meas)).aestronglyMeasurable
      · simp only [Real.norm_eq_abs, abs_mul, gaussianPDFReal_std, abs_of_pos (Real.exp_pos _),
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))),
          abs_of_nonneg hM]
        have := hFb (y + s₀)
        have h1 : |F (y + s₀)| * (|Polynomial.aeval y (Polynomial.hermite k)| *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)))) ≤
            M * (|Polynomial.aeval y (Polynomial.hermite k)| *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)))) :=
          mul_le_mul_of_nonneg_right this (by positivity)
        linarith)
    (by
      exact (hFm.mul (((Polynomial.continuous_aeval _).measurable.comp (measurable_id.sub_const s₀)).mul
        (hpdf_meas.comp (measurable_id.sub_const s₀)))).aestronglyMeasurable)
    (ae_of_all _ fun z s hs => by
      have hsR : |s| ≤ R := by
        have hdist : |s - s₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
        have : |s| - |s₀| ≤ |s - s₀| := abs_sub_abs_le_abs_sub s s₀
        linarith
      have hsq : -((z - s) ^ 2 / 2) ≤ R ^ 2 / 2 - z ^ 2 / 4 := by
        have h1 : (z - 2 * s) ^ 2 ≥ 0 := sq_nonneg _
        have h2 : s ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hsR)
        nlinarith
      have h1 : |z - s| ≤ R + |z| := by
        calc
          |z - s| ≤ |z| + |s| := abs_sub z s
          _ ≤ R + |z| := by linarith
      simp only [Real.norm_eq_abs, abs_mul, gaussianPDFReal_std,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)))]
      have hF : |F z| ≤ M := hFb z
      have hP : |Polynomial.aeval (z - s) (Polynomial.hermite (k + 1))| ≤
          C * (1 + R + |z|) ^ P.natDegree := by
        refine (hPbound (z - s)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC0
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hexp : Real.exp (-((z - s) ^ 2 / 2)) ≤ Real.exp (R ^ 2 / 2) * Real.exp (-(z ^ 2 / 4)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hmul1 : |Polynomial.aeval (z - s) (Polynomial.hermite (k + 1))| *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((z - s) ^ 2 / 2))) ≤
          (C * (1 + R + |z|) ^ P.natDegree) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (R ^ 2 / 2) * Real.exp (-(z ^ 2 / 4)))) :=
        mul_le_mul hP (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity)
      have hmul2 := mul_le_mul hF hmul1 (by positivity) hM
      refine hmul2.trans (le_of_eq ?_)
      dsimp only [bound]; ring)
    hbound_int
    (ae_of_all _ fun z s _ => by
      have hsub : HasDerivAt (fun t : ℝ => z - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub z
      have hhe := hasDerivAt_hermite_exp k (z - s)
      have hcomp := (HasDerivAt.comp s hhe hsub).fun_neg.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      have hpdf : HasDerivAt (fun t => Polynomial.aeval (z - t) (Polynomial.hermite k) *
          gaussianPDFReal 0 1 (z - t))
          (Polynomial.aeval (z - s) (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 (z - s)) s := by
        have hfn : (fun t => (Real.sqrt (2 * Real.pi))⁻¹ *
            -(-Polynomial.aeval (z - t) (Polynomial.hermite k) * Real.exp (-((z - t) ^ 2 / 2)))) =
            fun t => Polynomial.aeval (z - t) (Polynomial.hermite k) * gaussianPDFReal 0 1 (z - t) := by
          ext t; rw [gaussianPDFReal_std]; ring
        have hval : (Real.sqrt (2 * Real.pi))⁻¹ *
            -(Polynomial.aeval (z - s) (Polynomial.hermite (k + 1)) * Real.exp (-((z - s) ^ 2 / 2)) * -1) =
            Polynomial.aeval (z - s) (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 (z - s) := by
          rw [gaussianPDFReal_std]; ring
        rw [← hfn, ← hval]
        exact hcomp
      exact hpdf.const_mul (F z))
  have hgoal := hmain.2
  have hval : (∫ z, F z * (Polynomial.aeval (z - s₀) (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 (z - s₀))) =
      ∫ y, F (y + s₀) * Polynomial.aeval y (Polynomial.hermite (k + 1)) ∂gamma1 := by
    rw [integral_gamma1]
    have := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun z => F z * (Polynomial.aeval (z - s₀) (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 (z - s₀))) s₀
    rw [← this]
    congr 1; ext y; simp only [add_sub_cancel_right]; ring
  rw [← hval]
  exact hgoal

noncomputable def Phi (s : ℝ) : ℝ := ∫ y, sgn (y + s) ∂gamma1

lemma hasDerivAt_iteratedDeriv_Phi (r : ℕ) (s : ℝ) :
    iteratedDeriv r Phi s = ∫ y, sgn (y + s) * Polynomial.aeval y (Polynomial.hermite r) ∂gamma1 ∧
    HasDerivAt (iteratedDeriv r Phi)
      (∫ y, sgn (y + s) * Polynomial.aeval y (Polynomial.hermite (r + 1)) ∂gamma1) s := by
  induction r generalizing s with
  | zero =>
    have h0 : iteratedDeriv 0 Phi = fun t => ∫ y, sgn (y + t) * Polynomial.aeval y (Polynomial.hermite 0) ∂gamma1 := by
      ext t; simp [Phi, Polynomial.hermite_zero]
    rw [h0]
    exact ⟨rfl, hasDerivAt_integral_shift sgn measurable_sgn 1 zero_le_one (fun x => le_of_eq (sgn_abs_eq_one x)) 0 s⟩
  | succ r ih =>
    have hfun : iteratedDeriv (r + 1) Phi =
        fun t => ∫ y, sgn (y + t) * Polynomial.aeval y (Polynomial.hermite (r + 1)) ∂gamma1 := by
      ext t
      rw [iteratedDeriv_succ]
      exact (ih t).2.deriv
    rw [hfun]
    exact ⟨rfl, hasDerivAt_integral_shift sgn measurable_sgn 1 zero_le_one (fun x => le_of_eq (sgn_abs_eq_one x)) (r + 1) s⟩

def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

lemma three_gauss_linear_law (u₁ u₂ u₃ : ℝ) (hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) :
    (Measure.pi (fun _ : Fin 3 => gamma1)).map (fun x => u₁ * x 0 + u₂ * x 1 + u₃ * x 2) = gamma1 := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hmeas : Measurable (fun x : Fin 3 → ℝ => u₁ * x 0 + u₂ * x 1 + u₃ * x 2) := by fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  let f : (i : Fin 3) → ℝ → ℂ := fun i x => Complex.exp (↑x * ↑(t * vec3 u₁ u₂ u₃ i) * Complex.I)
  have hrew : (fun x : Fin 3 → ℝ => Complex.exp (↑t * ↑(u₁ * x 0 + u₂ * x 1 + u₃ * x 2) * Complex.I)) =
      fun x => ∏ i : Fin 3, f i (x i) := by
    ext x
    dsimp only [f]
    rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [vec3]
    push_cast
    ring
  have hcf : ∀ r : ℝ, ∫ x, Complex.exp (↑x * ↑r * Complex.I) ∂gamma1 =
      Complex.exp (-((r : ℂ) ^ 2 / 2)) := fun r => by
    have := charFun_gaussianReal (μ := 0) (v := 1) r
    rw [charFun_apply_real] at this
    simpa [gamma1, neg_div, mul_comm, mul_left_comm, mul_assoc] using this
  rw [hrew, integral_fin_nat_prod_eq_prod (E := fun _ : Fin 3 => ℝ) f]
  dsimp only [f]
  simp_rw [hcf]
  rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add, charFun_gaussianReal]
  simp only [vec3, Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, one_mul]
  congr 1
  have huC : (u₁ : ℂ) ^ 2 + (u₂ : ℂ) ^ 2 + (u₃ : ℂ) ^ 2 = 1 := by exact_mod_cast hu
  push_cast
  linear_combination -(t : ℂ) ^ 2 / 2 * huC

noncomputable def J3 (u₁ u₂ u₃ : ℝ) (p q : ℕ) (s : ℝ) : ℝ :=
  ∫ x : Fin 3 → ℝ,
    sgn (u₁ * x 0 + u₂ * x 1 + u₃ * x 2 + s) *
      Polynomial.aeval (x 0) (Polynomial.hermite p) *
      Polynomial.aeval (x 1) (Polynomial.hermite q)
    ∂(Measure.pi fun _ : Fin 3 => gamma1)

lemma integrable_J3_integrand (u₁ u₂ u₃ : ℝ) (p q : ℕ) (s : ℝ) :
    Integrable (fun x : Fin 3 → ℝ =>
      sgn (u₁ * x 0 + u₂ * x 1 + u₃ * x 2 + s) *
        Polynomial.aeval (x 0) (Polynomial.hermite p) *
        Polynomial.aeval (x 1) (Polynomial.hermite q))
      (Measure.pi fun _ : Fin 3 => gamma1) := by
  let domf : Fin 3 → ℝ → ℝ :=
    vec3 (fun y => |Polynomial.aeval y (Polynomial.hermite p)|)
         (fun y => |Polynomial.aeval y (Polynomial.hermite q)|)
         (fun _ => (1 : ℝ))
  have hdom : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3, domf i (x i))
      (Measure.pi fun _ : Fin 3 => gamma1) := by
    refine Integrable.fin_nat_prod (fun i => ?_)
    fin_cases i
    · exact (integrable_hermite_gamma1 p).abs
    · exact (integrable_hermite_gamma1 q).abs
    · exact integrable_const 1
  refine hdom.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (((measurable_sgn.comp (by fun_prop)).mul
      ((Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply 0))).mul
      ((Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply 1))).aestronglyMeasurable
  · rw [Fin.prod_univ_three]
    dsimp only [domf, vec3]
    simp only [mul_one, Real.norm_eq_abs, abs_mul, sgn_abs_eq_one, one_mul, le_rfl]

lemma J3_zero_zero (u₁ u₂ u₃ : ℝ) (hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) (s : ℝ) :
    J3 u₁ u₂ u₃ 0 0 s = Phi s := by
  unfold J3 Phi
  simp only [Polynomial.hermite_zero, map_one, mul_one]
  have hlaw := three_gauss_linear_law u₁ u₂ u₃ hu
  have hmeas : Measurable (fun x : Fin 3 → ℝ => u₁ * x 0 + u₂ * x 1 + u₃ * x 2) := by fun_prop
  have hm : AEStronglyMeasurable (fun y : ℝ => sgn (y + s))
      ((Measure.pi fun _ : Fin 3 => gamma1).map (fun x => u₁ * x 0 + u₂ * x 1 + u₃ * x 2)) := by
    exact (measurable_sgn.comp (measurable_id.add_const s)).aestronglyMeasurable
  have := integral_map hmeas.aemeasurable hm
  rw [hlaw] at this
  exact this.symm

lemma insertNth_one_eval (y : ℝ) (w : Fin 2 → ℝ) :
    (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 1 y w) 0 = w 0 ∧
    (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 1 y w) 1 = y ∧
    (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 1 y w) 2 = w 1 :=
  ⟨rfl, rfl, rfl⟩

lemma insertNth_zero_eval (y : ℝ) (w : Fin 2 → ℝ) :
    (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 0 y w) 0 = y ∧
    (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 0 y w) 1 = w 0 ∧
    (Fin.insertNth (α := fun _ : Fin 3 => ℝ) 0 y w) 2 = w 1 :=
  ⟨rfl, rfl, rfl⟩

lemma J3_step_q (u₁ u₂ u₃ : ℝ) (p q : ℕ) (s : ℝ) :
    HasDerivAt (fun t => J3 u₁ u₂ u₃ p q (s + u₂ * t)) (J3 u₁ u₂ u₃ p (q + 1) s) 0 := by
  let μ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => gamma1
  let G : ℝ → ℝ := fun y₁ =>
    ∫ w : Fin 2 → ℝ, sgn (u₁ * w 0 + u₂ * y₁ + u₃ * w 1 + s) *
      Polynomial.aeval (w 0) (Polynomial.hermite p) ∂μ2
  have hGm : Measurable G := by
    have hsm : StronglyMeasurable (fun z : ℝ × (Fin 2 → ℝ) =>
        sgn (u₁ * z.2 0 + u₂ * z.1 + u₃ * z.2 1 + s) *
          Polynomial.aeval (z.2 0) (Polynomial.hermite p)) :=
      ((measurable_sgn.comp (by fun_prop)).mul
        ((Polynomial.continuous_aeval _).measurable.comp ((measurable_pi_apply 0).comp measurable_snd))).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  set M : ℝ := ∫ w : Fin 2 → ℝ, |Polynomial.aeval (w 0) (Polynomial.hermite p)| ∂μ2
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hGb : ∀ y₁, |G y₁| ≤ M := fun y₁ => by
    calc
      |G y₁| ≤ ∫ w : Fin 2 → ℝ, |sgn (u₁ * w 0 + u₂ * y₁ + u₃ * w 1 + s) *
          Polynomial.aeval (w 0) (Polynomial.hermite p)| ∂μ2 :=
        abs_integral_le_integral_abs
      _ = M := by
        congr 1; ext w; rw [abs_mul, sgn_abs_eq_one, one_mul]
  have hsplit : ∀ (q' : ℕ) (t : ℝ),
      J3 u₁ u₂ u₃ p q' (s + u₂ * t) =
        ∫ y₁, G (y₁ + t) * Polynomial.aeval y₁ (Polynomial.hermite q') ∂gamma1 := by
    intro q' t
    unfold J3
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gamma1) 1).symm
    rw [← hmp.integral_comp']
    have hint_prod : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        sgn (u₁ * z.2 0 + u₂ * (z.1 + t) + u₃ * z.2 1 + s) *
          Polynomial.aeval (z.2 0) (Polynomial.hermite p) *
          Polynomial.aeval z.1 (Polynomial.hermite q')) (gamma1.prod μ2) := by
      have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
        (integrable_J3_integrand u₁ u₂ u₃ p q' (s + u₂ * t))
      refine h1.congr (ae_of_all _ fun z => ?_)
      simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rcases insertNth_one_eval z.1 z.2 with ⟨h0, h1', h2⟩
      rw [h0, h1', h2]
      ring_nf
    have hcongr : (fun z : ℝ × (Fin 2 → ℝ) =>
        sgn (u₁ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm z 0 +
          u₂ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm z 1 +
          u₃ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm z 2 + (s + u₂ * t)) *
          Polynomial.aeval ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm z 0) (Polynomial.hermite p) *
          Polynomial.aeval ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm z 1) (Polynomial.hermite q')) =
        fun z => sgn (u₁ * z.2 0 + u₂ * (z.1 + t) + u₃ * z.2 1 + s) *
          Polynomial.aeval (z.2 0) (Polynomial.hermite p) *
          Polynomial.aeval z.1 (Polynomial.hermite q') := by
      ext z
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rcases insertNth_one_eval z.1 z.2 with ⟨h0, h1', h2⟩
      rw [h0, h1', h2]
      ring_nf
    rw [hcongr, integral_prod _ hint_prod]
    congr 1; ext y₁
    dsimp only [G]
    rw [integral_mul_const]
  have hfun : (fun t => J3 u₁ u₂ u₃ p q (s + u₂ * t)) =
      fun t => ∫ y₁, G (y₁ + t) * Polynomial.aeval y₁ (Polynomial.hermite q) ∂gamma1 :=
    funext fun t => hsplit q t
  rw [hfun]
  have hres := hasDerivAt_integral_shift G hGm M hM0 hGb q 0
  have hval : ∫ y₁, G (y₁ + 0) * Polynomial.aeval y₁ (Polynomial.hermite (q + 1)) ∂gamma1 =
      J3 u₁ u₂ u₃ p (q + 1) s := by
    have := hsplit (q + 1) 0
    simpa using this.symm
  rwa [hval] at hres

lemma J3_step_p (u₁ u₂ u₃ : ℝ) (p : ℕ) (s : ℝ) :
    HasDerivAt (fun t => J3 u₁ u₂ u₃ p 0 (s + u₁ * t)) (J3 u₁ u₂ u₃ (p + 1) 0 s) 0 := by
  let μ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => gamma1
  let G : ℝ → ℝ := fun y₀ =>
    ∫ w : Fin 2 → ℝ, sgn (u₁ * y₀ + u₂ * w 0 + u₃ * w 1 + s) ∂μ2
  have hGm : Measurable G := by
    have hsm : StronglyMeasurable (fun z : ℝ × (Fin 2 → ℝ) =>
        sgn (u₁ * z.1 + u₂ * z.2 0 + u₃ * z.2 1 + s)) :=
      (measurable_sgn.comp (by fun_prop)).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  have hGb : ∀ y₀, |G y₀| ≤ 1 := fun y₀ => by
    calc
      |G y₀| ≤ ∫ w : Fin 2 → ℝ, |sgn (u₁ * y₀ + u₂ * w 0 + u₃ * w 1 + s)| ∂μ2 :=
        abs_integral_le_integral_abs
      _ = 1 := by simp [sgn_abs_eq_one, μ2, gamma1]
  have hsplit : ∀ (p' : ℕ) (t : ℝ),
      J3 u₁ u₂ u₃ p' 0 (s + u₁ * t) =
        ∫ y₀, G (y₀ + t) * Polynomial.aeval y₀ (Polynomial.hermite p') ∂gamma1 := by
    intro p' t
    unfold J3
    simp only [Polynomial.hermite_zero, map_one, mul_one]
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gamma1) 0).symm
    rw [← hmp.integral_comp']
    have hint_prod : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        sgn (u₁ * (z.1 + t) + u₂ * z.2 0 + u₃ * z.2 1 + s) *
          Polynomial.aeval z.1 (Polynomial.hermite p')) (gamma1.prod μ2) := by
      have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
        (integrable_J3_integrand u₁ u₂ u₃ p' 0 (s + u₁ * t))
      refine h1.congr (ae_of_all _ fun z => ?_)
      simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Polynomial.hermite_zero, map_one, mul_one]
      rcases insertNth_zero_eval z.1 z.2 with ⟨h0, h1', h2⟩
      rw [h0, h1', h2]
      ring_nf
    have hcongr : (fun z : ℝ × (Fin 2 → ℝ) =>
        sgn (u₁ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm z 0 +
          u₂ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm z 1 +
          u₃ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm z 2 + (s + u₁ * t)) *
          Polynomial.aeval ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm z 0) (Polynomial.hermite p')) =
        fun z => sgn (u₁ * (z.1 + t) + u₂ * z.2 0 + u₃ * z.2 1 + s) *
          Polynomial.aeval z.1 (Polynomial.hermite p') := by
      ext z
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rcases insertNth_zero_eval z.1 z.2 with ⟨h0, h1', h2⟩
      rw [h0, h1', h2]
      ring_nf
    rw [hcongr, integral_prod _ hint_prod]
    congr 1; ext y₀
    dsimp only [G]
    rw [integral_mul_const]
  have hfun : (fun t => J3 u₁ u₂ u₃ p 0 (s + u₁ * t)) =
      fun t => ∫ y₀, G (y₀ + t) * Polynomial.aeval y₀ (Polynomial.hermite p) ∂gamma1 :=
    funext fun t => hsplit p t
  rw [hfun]
  have hres := hasDerivAt_integral_shift G hGm 1 zero_le_one hGb p 0
  have hval : ∫ y₀, G (y₀ + 0) * Polynomial.aeval y₀ (Polynomial.hermite (p + 1)) ∂gamma1 =
      J3 u₁ u₂ u₃ (p + 1) 0 s := by
    have := hsplit (p + 1) 0
    simpa using this.symm
  rwa [hval] at hres

lemma J3_eq_iteratedDeriv (u₁ u₂ u₃ : ℝ) (hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1)
    (p q : ℕ) (s : ℝ) :
    J3 u₁ u₂ u₃ p q s = u₁ ^ p * u₂ ^ q * iteratedDeriv (p + q) Phi s := by
  induction q generalizing s with
  | zero =>
    simp only [pow_zero, mul_one, add_zero]
    induction p generalizing s with
    | zero =>
      simp only [pow_zero, one_mul, iteratedDeriv_zero]
      exact J3_zero_zero u₁ u₂ u₃ hu s
    | succ p ih =>
      have h1 := J3_step_p u₁ u₂ u₃ p s
      have hfun : (fun t => J3 u₁ u₂ u₃ p 0 (s + u₁ * t)) =
          fun t => u₁ ^ p * iteratedDeriv p Phi (s + u₁ * t) := funext fun t => ih (s + u₁ * t)
      rw [hfun] at h1
      have hphi := (hasDerivAt_iteratedDeriv_Phi p s).2
      rw [← (hasDerivAt_iteratedDeriv_Phi (p + 1) s).1] at hphi
      have hphi' : HasDerivAt (iteratedDeriv p Phi) (iteratedDeriv (p + 1) Phi s) (s + u₁ * 0) := by
        simpa only [mul_zero, add_zero] using hphi
      have hlin : HasDerivAt (fun t : ℝ => s + u₁ * t) u₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul u₁).const_add s
      have h2 : HasDerivAt (fun t => u₁ ^ p * iteratedDeriv p Phi (s + u₁ * t))
          (u₁ ^ (p + 1) * iteratedDeriv (p + 1) Phi s) 0 := by
        have hc := (HasDerivAt.comp (0 : ℝ) hphi' hlin).const_mul (u₁ ^ p)
        have hval : u₁ ^ p * (iteratedDeriv (p + 1) Phi s * u₁) =
            u₁ ^ (p + 1) * iteratedDeriv (p + 1) Phi s := by rw [pow_succ]; ring
        rw [← hval]
        exact hc
      exact h1.unique h2
  | succ q ih =>
    have h1 := J3_step_q u₁ u₂ u₃ p q s
    have hfun : (fun t => J3 u₁ u₂ u₃ p q (s + u₂ * t)) =
        fun t => u₁ ^ p * u₂ ^ q * iteratedDeriv (p + q) Phi (s + u₂ * t) :=
      funext fun t => ih (s + u₂ * t)
    rw [hfun] at h1
    have hphi := (hasDerivAt_iteratedDeriv_Phi (p + q) s).2
    rw [← (hasDerivAt_iteratedDeriv_Phi (p + q + 1) s).1] at hphi
    have hphi' : HasDerivAt (iteratedDeriv (p + q) Phi) (iteratedDeriv (p + q + 1) Phi s) (s + u₂ * 0) := by
      simpa only [mul_zero, add_zero] using hphi
    have hlin : HasDerivAt (fun t : ℝ => s + u₂ * t) u₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul u₂).const_add s
    have h2 : HasDerivAt (fun t => u₁ ^ p * u₂ ^ q * iteratedDeriv (p + q) Phi (s + u₂ * t))
        (u₁ ^ p * u₂ ^ (q + 1) * iteratedDeriv (p + (q + 1)) Phi s) 0 := by
      have hc := (HasDerivAt.comp (0 : ℝ) hphi' hlin).const_mul (u₁ ^ p * u₂ ^ q)
      have hval : u₁ ^ p * u₂ ^ q * (iteratedDeriv (p + q + 1) Phi s * u₂) =
          u₁ ^ p * u₂ ^ (q + 1) * iteratedDeriv (p + (q + 1)) Phi s := by
        rw [pow_succ, show p + (q + 1) = p + q + 1 by omega]; ring
      rw [← hval]
      exact hc
    exact h1.unique h2

/-- Hermite coefficient on `gradedGaussian` vanishes if `α` has a variable outside `{v₁, v₂, v₃}`. -/
lemma hcoeff_linear_zero_of_outside {v₁ v₂ v₃ : GVar} {u₁ u₂ u₃ : ℝ}
    {α : GVar →₀ ℕ} {v : GVar}
    (hv : v ∈ α.support) (h1 : v ≠ v₁) (h2 : v ≠ v₂) (h3 : v ≠ v₃) :
    hcoeff (fun x => sgn (u₁ * x v₁ + u₂ * x v₂ + u₃ * x v₃)) α = 0 := by
  unfold hcoeff
  let S : Finset GVar := insert v₁ (insert v₂ (insert v₃ α.support))
  have hv₁S : v₁ ∈ S := Finset.mem_insert_self _ _
  have hv₂S : v₂ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hv₃S : v₃ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hαS : α.support ⊆ S := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
  have hvS : v ∈ S := hαS hv
  let fS : (S → ℝ) → ℝ := fun y =>
    sgn (u₁ * y ⟨v₁, hv₁S⟩ + u₂ * y ⟨v₂, hv₂S⟩ + u₃ * y ⟨v₃, hv₃S⟩) *
      ∏ w ∈ α.support.attach, psi (α w.1) (y ⟨w.1, hαS w.2⟩)
  have hEq : (fun x : GPoint => sgn (u₁ * x v₁ + u₂ * x v₂ + u₃ * x v₃) * psiMulti α x) =
      fun x => fS (S.restrict x) := by
    ext x
    dsimp only [fS, psiMulti, Finset.restrict]
    congr 1
    rw [Finsupp.prod]
    simpa using (Finset.prod_attach α.support (fun w => psi (α w) (x w))).symm
  rw [hEq]
  have hfSm : AEStronglyMeasurable fS (Measure.pi fun _ : S => gamma1) := by
    refine ((measurable_sgn.comp (by fun_prop)).mul ?_).aestronglyMeasurable
    refine Finset.measurable_prod _ fun w _ => ?_
    exact ((Polynomial.continuous_aeval (Polynomial.hermite (α w.1))).measurable.div_const _).comp
      (measurable_pi_apply (a := (⟨w.1, hαS w.2⟩ : S)))
  have hrestr : ∫ x, fS (S.restrict x) ∂gradedGaussian =
      ∫ y, fS y ∂Measure.pi (fun _ : S => gamma1) :=
    MeasureTheory.integral_restrict_infinitePi (μ := fun _ : GVar => gamma1) hfSm
  rw [hrestr]
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  let e0 : S ≃ Fin (m + 1) := (Fintype.equivFin S).trans (Equiv.cast (by rw [Fintype.card_coe, hm]))
  let j0 : Fin (m + 1) := e0 ⟨v, hvS⟩
  let e : S ≃ Fin (m + 1) := e0.trans (Equiv.swap j0 0)
  have hev : e ⟨v, hvS⟩ = 0 := by simp [e, j0]
  have hmp1 := (measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => gamma1) e).symm
  rw [← hmp1.integral_comp']
  have hmp2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gamma1) 0).symm
  rw [← hmp2.integral_comp']
  let rest : (Fin m → ℝ) → ℝ := fun tail =>
    let y : S → ℝ := fun w =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (0, tail) (e w)
    sgn (u₁ * y ⟨v₁, hv₁S⟩ + u₂ * y ⟨v₂, hv₂S⟩ + u₃ * y ⟨v₃, hv₃S⟩) *
      ∏ w ∈ (α.support.erase v).attach, psi (α w.1) (y ⟨w.1, hαS (Finset.mem_of_mem_erase w.2)⟩)
  have hfac : ∀ z : ℝ × (Fin m → ℝ),
      fS ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) e).symm
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z)) =
      psi (α v) z.1 * rest z.2 := by
    intro z
    have hcoord : ∀ (w : S) (hw : w.1 ≠ v),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e w) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (0, z.2) (e w) := by
      intro w hw
      have hne : e w ≠ 0 := by
        intro h0
        have := e.injective (h0.trans hev.symm)
        exact hw (congrArg Subtype.val this)
      obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hne
      simp only [hk, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero, Fin.cons_succ]
    have hcoord_v :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e ⟨v, hvS⟩) = z.1 := by
      simp [hev, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    dsimp only [fS, rest]
    simp only [MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
      Equiv.piCongrLeft_symm_apply]
    have hsgn_eq :
        sgn (u₁ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e ⟨v₁, hv₁S⟩) +
          u₂ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e ⟨v₂, hv₂S⟩) +
          u₃ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e ⟨v₃, hv₃S⟩)) =
        sgn (u₁ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (0, z.2) (e ⟨v₁, hv₁S⟩) +
          u₂ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (0, z.2) (e ⟨v₂, hv₂S⟩) +
          u₃ * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (0, z.2) (e ⟨v₃, hv₃S⟩)) := by
      rw [hcoord ⟨v₁, hv₁S⟩ h1.symm, hcoord ⟨v₂, hv₂S⟩ h2.symm, hcoord ⟨v₃, hv₃S⟩ h3.symm]
    rw [hsgn_eq]
    have hprod_eq :
        (∏ w ∈ α.support.attach,
          psi (α w.1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e ⟨w.1, hαS w.2⟩))) =
        psi (α v) z.1 *
          ∏ w ∈ (α.support.erase v).attach,
            psi (α w.1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (0, z.2)
              (e ⟨w.1, hαS (Finset.mem_of_mem_erase w.2)⟩)) := by
      have h1' : (∏ w ∈ α.support.attach,
          psi (α w.1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e ⟨w.1, hαS w.2⟩))) =
          ∏ w ∈ α.support, if hw : w ∈ α.support then
            psi (α w) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z (e ⟨w, hαS hw⟩))
          else 1 := by
        rw [← Finset.prod_attach α.support]
        refine Finset.prod_congr rfl fun w _ => by simp [w.2]
      rw [h1', ← Finset.mul_prod_erase _ _ hv, dif_pos hv, hcoord_v]
      congr 1
      rw [← Finset.prod_attach (α.support.erase v)]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hwm : w.1 ∈ α.support := Finset.mem_of_mem_erase w.2
      have hne : w.1 ≠ v := Finset.ne_of_mem_erase w.2
      rw [dif_pos hwm, hcoord ⟨w.1, hαS hwm⟩ hne]
    rw [hprod_eq]
    ring
  simp_rw [hfac]
  rw [integral_prod_mul, integral_psi_eq_zero (α v) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)), zero_mul]

/-- Exact value of `hcoeff` when `α.support ⊆ {v₁, v₂}` and `v₁, v₂, v₃` are distinct. -/
lemma hcoeff_linear_on_pair {v₁ v₂ v₃ : GVar} {u₁ u₂ u₃ : ℝ}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1)
    {α : GVar →₀ ℕ} (hsupp : α.support ⊆ {v₁, v₂}) :
    hcoeff (fun x => sgn (u₁ * x v₁ + u₂ * x v₂ + u₃ * x v₃)) α =
      (Real.sqrt (((α v₁).factorial : ℝ)) * Real.sqrt (((α v₂).factorial : ℝ)))⁻¹ *
        (u₁ ^ (α v₁) * u₂ ^ (α v₂) *
          (∫ y, sgn y * Polynomial.aeval y (Polynomial.hermite (α v₁ + α v₂)) ∂gamma1)) := by
  unfold hcoeff
  let S : Finset GVar := {v₁, v₂, v₃}
  have hv₁S : v₁ ∈ S := by simp [S]
  have hv₂S : v₂ ∈ S := by simp [S]
  have hv₃S : v₃ ∈ S := by simp [S]
  have hpsi_eq : ∀ x : GPoint, psiMulti α x = psi (α v₁) (x v₁) * psi (α v₂) (x v₂) := by
    intro x
    unfold psiMulti
    rw [Finsupp.prod]
    have hsub : ∏ v ∈ α.support, psi (α v) (x v) = ∏ v ∈ ({v₁, v₂} : Finset GVar), psi (α v) (x v) := by
      refine Finset.prod_subset hsupp fun w _ hwn => ?_
      have hw0 : α w = 0 := Finsupp.notMem_support_iff.mp hwn
      simp [hw0, psi, Polynomial.hermite_zero]
    rw [hsub, Finset.prod_pair h12]
  simp_rw [hpsi_eq]
  let fS : (S → ℝ) → ℝ := fun y =>
    sgn (u₁ * y ⟨v₁, hv₁S⟩ + u₂ * y ⟨v₂, hv₂S⟩ + u₃ * y ⟨v₃, hv₃S⟩) *
      (psi (α v₁) (y ⟨v₁, hv₁S⟩) * psi (α v₂) (y ⟨v₂, hv₂S⟩))
  have hfSm : AEStronglyMeasurable fS (Measure.pi fun _ : S => gamma1) := by
    have hm1 : Measurable (fun y : S → ℝ => psi (α v₁) (y ⟨v₁, hv₁S⟩)) :=
      ((Polynomial.continuous_aeval (Polynomial.hermite (α v₁))).measurable.div_const _).comp
        (measurable_pi_apply (a := (⟨v₁, hv₁S⟩ : S)))
    have hm2 : Measurable (fun y : S → ℝ => psi (α v₂) (y ⟨v₂, hv₂S⟩)) :=
      ((Polynomial.continuous_aeval (Polynomial.hermite (α v₂))).measurable.div_const _).comp
        (measurable_pi_apply (a := (⟨v₂, hv₂S⟩ : S)))
    exact ((measurable_sgn.comp (by fun_prop)).mul (hm1.mul hm2)).aestronglyMeasurable
  have hEq : (fun x : GPoint => sgn (u₁ * x v₁ + u₂ * x v₂ + u₃ * x v₃) *
      (psi (α v₁) (x v₁) * psi (α v₂) (x v₂))) = fun x => fS (S.restrict x) := rfl
  rw [hEq]
  have hrestr : ∫ x, fS (S.restrict x) ∂gradedGaussian =
      ∫ y, fS y ∂Measure.pi (fun _ : S => gamma1) :=
    MeasureTheory.integral_restrict_infinitePi (μ := fun _ : GVar => gamma1) hfSm
  rw [hrestr]
  let toS : Fin 3 → S := vec3 ⟨v₁, hv₁S⟩ ⟨v₂, hv₂S⟩ ⟨v₃, hv₃S⟩
  have hinj : Function.Injective toS := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [toS, vec3]
  have hsurj : Function.Surjective toS := by
    rintro ⟨w, hw⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let e : Fin 3 ≃ S := Equiv.ofBijective toS ⟨hinj, hsurj⟩
  have hmp := (measurePreserving_piCongrLeft (fun _ : S => gamma1) e)
  rw [← hmp.integral_comp']
  have hrew : (fun x : Fin 3 → ℝ => fS (MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) e x)) =
      fun x => (Real.sqrt (((α v₁).factorial : ℝ)) * Real.sqrt (((α v₂).factorial : ℝ)))⁻¹ *
        (sgn (u₁ * x 0 + u₂ * x 1 + u₃ * x 2 + 0) *
          Polynomial.aeval (x 0) (Polynomial.hermite (α v₁)) *
          Polynomial.aeval (x 1) (Polynomial.hermite (α v₂))) := by
    ext x
    dsimp only [fS, psi]
    have h0 : MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) e x ⟨v₁, hv₁S⟩ = x 0 := by
      have : e.symm ⟨v₁, hv₁S⟩ = 0 := e.symm_apply_eq.mpr rfl
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, this]
    have h1 : MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) e x ⟨v₂, hv₂S⟩ = x 1 := by
      have : e.symm ⟨v₂, hv₂S⟩ = 1 := e.symm_apply_eq.mpr rfl
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, this]
    have h2 : MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) e x ⟨v₃, hv₃S⟩ = x 2 := by
      have : e.symm ⟨v₃, hv₃S⟩ = 2 := e.symm_apply_eq.mpr rfl
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, this]
    rw [h0, h1, h2, add_zero]
    ring
  rw [hrew, integral_const_mul]
  change (Real.sqrt (((α v₁).factorial : ℝ)) * Real.sqrt (((α v₂).factorial : ℝ)))⁻¹ *
      J3 u₁ u₂ u₃ (α v₁) (α v₂) 0 = _
  rw [J3_eq_iteratedDeriv u₁ u₂ u₃ hu, (hasDerivAt_iteratedDeriv_Phi (α v₁ + α v₂) 0).1]
  simp only [add_zero]


lemma roundFG_binom {i d : ℕ} (hi : 17 ≤ i) (hd : d ∈ tableDegrees) (hd2 : 2 ≤ d)
    (hzero : ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ d → pcoef i m = 0) :
    (roundF i = fun x =>
      sgn (Real.sqrt |pcoef i 1| * x (gradeVar 1) + Real.sqrt |pcoef i d| * x (gradeVar d) +
        Real.sqrt (1 - (|pcoef i 1| + |pcoef i d|)) * x (g1 2))) ∧
    (roundG i = fun x =>
      sgn ((sgn (pcoef i 1) * Real.sqrt |pcoef i 1|) * x (gradeVar 1) +
        (sgn (pcoef i d) * Real.sqrt |pcoef i d|) * x (gradeVar d) +
        Real.sqrt (1 - (|pcoef i 1| + |pcoef i d|)) * x (g1 3))) := by
  have h1 : (1 : ℕ) ∈ tableDegrees := by decide
  have hd' : d ∈ tableDegrees.erase 1 := Finset.mem_erase.mpr ⟨by omega, hd⟩
  have hsum_tab : ∑ k ∈ tableDegrees, |pcoef i k| = |pcoef i 1| + |pcoef i d| := by
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ hd']
    have hrest : ∑ k ∈ (tableDegrees.erase 1).erase d, |pcoef i k| = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_erase] at hk
      rw [hzero k hk.2.2 hk.2.1 hk.1, abs_zero]
    rw [hrest, add_zero]
  have hne14 : i ≠ 14 := by omega
  constructor
  · ext x
    unfold roundF Wfun
    simp only [hne14, ↓reduceIte, hi, hsum_tab]
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ hd']
    have hrest : ∑ k ∈ (tableDegrees.erase 1).erase d, Real.sqrt |pcoef i k| * x (gradeVar k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_erase] at hk
      rw [hzero k hk.2.2 hk.2.1 hk.1, abs_zero, Real.sqrt_zero, zero_mul]
    rw [hrest, add_zero]
  · ext x
    unfold roundG Wfun'
    simp only [hne14, ↓reduceIte, hi, hsum_tab]
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ hd']
    have hrest : ∑ k ∈ (tableDegrees.erase 1).erase d,
        sgn (pcoef i k) * Real.sqrt |pcoef i k| * x (gradeVar k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_erase] at hk
      rw [hzero k hk.2.2 hk.2.1 hk.1, abs_zero, Real.sqrt_zero, mul_zero, zero_mul]
    rw [hrest, add_zero]

lemma binom_pow_coeff_eq_sum_q (a b : ℝ) (d m k : ℕ) (hd2 : 2 ≤ d) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ (2 * k + 1)).coeff m =
      ∑ q ∈ Finset.range (m / d + 1),
        if (m - d * q) + q = 2 * k + 1 then
          (Nat.choose (2 * k + 1) q : ℝ) * a ^ (m - d * q) * b ^ q
        else 0 := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (2 * k + 2),
      ((Polynomial.C b * Polynomial.X ^ d) ^ j * (Polynomial.C a * Polynomial.X) ^ (2 * k + 1 - j) *
        (Nat.choose (2 * k + 1) j : Polynomial ℝ)).coeff m =
      if d * j + (2 * k + 1 - j) = m then
        (Nat.choose (2 * k + 1) j : ℝ) * a ^ (2 * k + 1 - j) * b ^ j
      else 0 := by
    intro j _
    have heq : (Polynomial.C b * Polynomial.X ^ d) ^ j * (Polynomial.C a * Polynomial.X) ^ (2 * k + 1 - j) *
        (Nat.choose (2 * k + 1) j : Polynomial ℝ) =
        Polynomial.C ((Nat.choose (2 * k + 1) j : ℝ) * a ^ (2 * k + 1 - j) * b ^ j) *
          Polynomial.X ^ (d * j + (2 * k + 1 - j)) := by
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← Polynomial.C_eq_natCast,
        pow_add, map_mul, map_mul]
      ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
    by_cases he : m = d * j + (2 * k + 1 - j)
    · simp [he]
    · simp [he, Ne.symm he]
  rw [Finset.sum_congr rfl hterm]
  let N := max (2 * k + 2) (m / d + 1)
  have hL :
      (∑ j ∈ Finset.range (2 * k + 2),
        if d * j + (2 * k + 1 - j) = m then
          (Nat.choose (2 * k + 1) j : ℝ) * a ^ (2 * k + 1 - j) * b ^ j
        else 0) =
      ∑ j ∈ Finset.range N,
        if j ≤ 2 * k + 1 ∧ d * j + (2 * k + 1 - j) = m then
          (Nat.choose (2 * k + 1) j : ℝ) * a ^ (2 * k + 1 - j) * b ^ j
        else 0 := by
    have h1 :
        (∑ j ∈ Finset.range (2 * k + 2),
          if d * j + (2 * k + 1 - j) = m then
            (Nat.choose (2 * k + 1) j : ℝ) * a ^ (2 * k + 1 - j) * b ^ j
          else 0) =
        ∑ j ∈ Finset.range (2 * k + 2),
          if j ≤ 2 * k + 1 ∧ d * j + (2 * k + 1 - j) = m then
            (Nat.choose (2 * k + 1) j : ℝ) * a ^ (2 * k + 1 - j) * b ^ j
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hj']
    rw [h1]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hjn => ?_
    have hj' : ¬ j ≤ 2 * k + 1 := by simp only [Finset.mem_range] at hjn; omega
    simp [hj']
  have hR :
      (∑ q ∈ Finset.range (m / d + 1),
        if (m - d * q) + q = 2 * k + 1 then
          (Nat.choose (2 * k + 1) q : ℝ) * a ^ (m - d * q) * b ^ q
        else 0) =
      ∑ q ∈ Finset.range N,
        if q ≤ m / d ∧ (m - d * q) + q = 2 * k + 1 then
          (Nat.choose (2 * k + 1) q : ℝ) * a ^ (m - d * q) * b ^ q
        else 0 := by
    have h1 :
        (∑ q ∈ Finset.range (m / d + 1),
          if (m - d * q) + q = 2 * k + 1 then
            (Nat.choose (2 * k + 1) q : ℝ) * a ^ (m - d * q) * b ^ q
          else 0) =
        ∑ q ∈ Finset.range (m / d + 1),
          if q ≤ m / d ∧ (m - d * q) + q = 2 * k + 1 then
            (Nat.choose (2 * k + 1) q : ℝ) * a ^ (m - d * q) * b ^ q
          else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' : q ≤ m / d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp [hq']
    rw [h1]
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun q _ hqn => ?_
    have hq' : ¬ q ≤ m / d := by simp only [Finset.mem_range] at hqn; omega
    simp [hq']
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : (j ≤ 2 * k + 1 ∧ d * j + (2 * k + 1 - j) = m) ↔
      (j ≤ m / d ∧ (m - d * j) + j = 2 * k + 1) := by
    constructor
    · rintro ⟨hj1, hjeq⟩
      have hdj : d * j ≤ m := by omega
      have hdiv : j ≤ m / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)
      exact ⟨hdiv, by omega⟩
    · rintro ⟨hjdiv, hjeq⟩
      have hdj : d * j ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hjdiv
        linarith
      exact ⟨by omega, by omega⟩
  by_cases h1 : j ≤ 2 * k + 1 ∧ d * j + (2 * k + 1 - j) = m
  · have h2 := hiff.mp h1
    rw [if_pos h1, if_pos h2]
    have hdj : d * j ≤ m := by omega
    have heq : 2 * k + 1 - j = m - d * j := by omega
    rw [heq]
  · have h2 : ¬ (j ≤ m / d ∧ (m - d * j) + j = 2 * k + 1) := fun h => h1 (hiff.mpr h)
    rw [if_neg h1, if_neg h2]

lemma gradeVar_fst (k : ℕ) (hk : 1 ≤ k) : ((gradeVar k).1 : ℕ) = k := by
  cases k with
  | zero => omega
  | succ n => rfl

lemma pair_hcoeff_prod_val {a b c : ℝ} {d p q : ℕ}
    (hd2 : 2 ≤ d) (hc0 : 0 ≤ c) (habc : |a| + |b| + c = 1) :
    let α : GVar →₀ ℕ := Finsupp.single (gradeVar 1) p + Finsupp.single (gradeVar d) q
    hcoeff (fun x => sgn (Real.sqrt |a| * x (gradeVar 1) + Real.sqrt |b| * x (gradeVar d) +
        Real.sqrt c * x (g1 2))) α *
    hcoeff (fun x => sgn ((sgn a * Real.sqrt |a|) * x (gradeVar 1) +
        (sgn b * Real.sqrt |b|) * x (gradeVar d) + Real.sqrt c * x (g1 3))) α =
      if Even (p + q) then 0
      else
        let k := (p + q - 1) / 2
        (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
          ((Nat.choose (2 * k + 1) q : ℝ) * a ^ p * b ^ q) := by
  intro α
  have hv1d : gradeVar 1 ≠ gradeVar d := by
    intro h
    have := congrArg (fun v : GVar => (v.1 : ℕ)) h
    rw [gradeVar_fst 1 le_rfl, gradeVar_fst d (by omega)] at this
    omega
  have hv12 : gradeVar 1 ≠ g1 2 := by
    intro h; have := congrArg Prod.snd h; simp [gradeVar, g1] at this
  have hv13 : gradeVar 1 ≠ g1 3 := by
    intro h; have := congrArg Prod.snd h; simp [gradeVar, g1] at this
  have hvd2 : gradeVar d ≠ g1 2 := by
    intro h; have := congrArg Prod.snd h; simp [gradeVar, g1] at this
  have hvd3 : gradeVar d ≠ g1 3 := by
    intro h; have := congrArg Prod.snd h; simp [gradeVar, g1] at this
  have hu1 : (Real.sqrt |a|) ^ 2 + (Real.sqrt |b|) ^ 2 + (Real.sqrt c) ^ 2 = 1 := by
    rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hc0]
    exact habc
  have hu2 : (sgn a * Real.sqrt |a|) ^ 2 + (sgn b * Real.sqrt |b|) ^ 2 + (Real.sqrt c) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, sgn_sq, sgn_sq, one_mul, one_mul]
    exact hu1
  have hsupp : α.support ⊆ {gradeVar 1, gradeVar d} := by
    intro w hw
    simp only [α, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    simp [h.1.symm, h.2.symm] at hw
  have hα1 : α (gradeVar 1) = p := by simp [α, hv1d.symm]
  have hαd : α (gradeVar d) = q := by simp [α, hv1d]
  rw [hcoeff_linear_on_pair hv1d hv12 hvd2 hu1 hsupp,
    hcoeff_linear_on_pair hv1d hv13 hvd3 hu2 hsupp,
    hα1, hαd]
  have hmul_ab : (Real.sqrt |a|) ^ p * (sgn a * Real.sqrt |a|) ^ p = a ^ p := by
    rw [← mul_pow]
    congr 1
    have : sgn a * |a| = a := by
      unfold sgn
      by_cases ha0 : 0 ≤ a
      · simp [ha0, abs_of_nonneg ha0]
      · simp [ha0, abs_of_neg (lt_of_not_ge ha0)]
    calc
      Real.sqrt |a| * (sgn a * Real.sqrt |a|) = sgn a * (Real.sqrt |a| * Real.sqrt |a|) := by ring
      _ = sgn a * |a| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = a := this
  have hmul_bb : (Real.sqrt |b|) ^ q * (sgn b * Real.sqrt |b|) ^ q = b ^ q := by
    rw [← mul_pow]
    congr 1
    have : sgn b * |b| = b := by
      unfold sgn
      by_cases hb0 : 0 ≤ b
      · simp [hb0, abs_of_nonneg hb0]
      · simp [hb0, abs_of_neg (lt_of_not_ge hb0)]
    calc
      Real.sqrt |b| * (sgn b * Real.sqrt |b|) = sgn b * (Real.sqrt |b| * Real.sqrt |b|) := by ring
      _ = sgn b * |b| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = b := this
  have hpsi_rel : (∫ y, sgn y * Polynomial.aeval y (Polynomial.hermite (p + q)) ∂gamma1) =
      Real.sqrt (((p + q).factorial : ℝ)) * (∫ y, sgn y * psi (p + q) y ∂gamma1) := by
    unfold psi
    simp_rw [← mul_div_assoc, integral_div]
    rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
  by_cases hev : Even (p + q)
  · rw [if_pos hev]
    obtain ⟨r, hr⟩ := hev
    have h2r : p + q = 2 * r := by omega
    rw [h2r] at hpsi_rel ⊢
    rw [hpsi_rel, integral_sgn_psi_even r, mul_zero]
    ring
  · rw [if_neg hev]
    have hodd : Odd (p + q) := Nat.not_even_iff_odd.mp hev
    obtain ⟨k, hk⟩ := hodd
    have hk_eq : (p + q - 1) / 2 = k := by omega
    dsimp only
    rw [hk_eq, hpsi_rel, show p + q = 2 * k + 1 by omega]
    have hsq : (Real.sqrt (((2 * k + 1).factorial : ℝ)) * (∫ y, sgn y * psi (2 * k + 1) y ∂gamma1)) ^ 2 =
        (((2 * k + 1).factorial : ℝ)) *
          ((2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1)))) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), integral_sgn_psi_odd_sq k]
    have hchoose : (Nat.choose (2 * k + 1) q : ℝ) * (q.factorial : ℝ) * (p.factorial : ℝ) =
        ((2 * k + 1).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * k + 1 by omega)
      rw [show 2 * k + 1 - q = p by omega] at this
      exact_mod_cast this
    have hp_fac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq_fac : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc
      (Real.sqrt (p.factorial : ℝ) * Real.sqrt (q.factorial : ℝ))⁻¹ *
          ((Real.sqrt |a|) ^ p * (Real.sqrt |b|) ^ q *
            (Real.sqrt (((2 * k + 1).factorial : ℝ)) * ∫ y, sgn y * psi (2 * k + 1) y ∂gamma1)) *
        ((Real.sqrt (p.factorial : ℝ) * Real.sqrt (q.factorial : ℝ))⁻¹ *
          ((sgn a * Real.sqrt |a|) ^ p * (sgn b * Real.sqrt |b|) ^ q *
            (Real.sqrt (((2 * k + 1).factorial : ℝ)) * ∫ y, sgn y * psi (2 * k + 1) y ∂gamma1)))
          = ((Real.sqrt (p.factorial : ℝ) * Real.sqrt (q.factorial : ℝ)) ^ 2)⁻¹ *
              (((Real.sqrt |a|) ^ p * (sgn a * Real.sqrt |a|) ^ p) *
                ((Real.sqrt |b|) ^ q * (sgn b * Real.sqrt |b|) ^ q)) *
              (Real.sqrt (((2 * k + 1).factorial : ℝ)) * ∫ y, sgn y * psi (2 * k + 1) y ∂gamma1) ^ 2 := by ring
      _ = ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ * (a ^ p * b ^ q) *
            (((2 * k + 1).factorial : ℝ) *
              ((2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))))) := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
              hmul_ab, hmul_bb, hsq]
      _ = (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
            ((Nat.choose (2 * k + 1) q : ℝ) * a ^ p * b ^ q) := by
            rw [← hchoose]; field_simp

lemma Hcoef_eq_sum_q {i d : ℕ} (hi : 17 ≤ i) (hd : d ∈ tableDegrees) (hd2 : 2 ≤ d)
    (hzero : ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ d → pcoef i m = 0) (m : ℕ) :
    Hcoef i m =
      ∑ q ∈ Finset.range (m / d + 1),
        hcoeff (roundF i) (Finsupp.single (gradeVar 1) (m - d * q) + Finsupp.single (gradeVar d) q) *
        hcoeff (roundG i) (Finsupp.single (gradeVar 1) (m - d * q) + Finsupp.single (gradeVar d) q) := by
  rcases roundFG_binom hi hd hd2 hzero with ⟨hF, hG⟩
  have hv1d : gradeVar 1 ≠ gradeVar d := by
    intro h
    have := congrArg (fun v : GVar => (v.1 : ℕ)) h
    rw [gradeVar_fst 1 le_rfl, gradeVar_fst d (by omega)] at this
    omega
  let mkα : ℕ → GVar →₀ ℕ := fun q =>
    Finsupp.single (gradeVar 1) (m - d * q) + Finsupp.single (gradeVar d) q
  have hgrade_mkα : ∀ q, q ≤ m / d → GrothendieckPD.Digits.grade (mkα q) = m := by
    intro q hq
    have hdq : d * q ≤ m := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hq
      linarith
    unfold GrothendieckPD.Digits.grade mkα
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      gradeVar_fst 1 le_rfl, gradeVar_fst d (by omega)]
    omega
  have hzero_out : ∀ α : GVar →₀ ℕ, ¬ (α.support ⊆ {gradeVar 1, gradeVar d}) →
      hcoeff (roundF i) α * hcoeff (roundG i) α = 0 := by
    intro α hns
    rw [Finset.not_subset] at hns
    obtain ⟨v, hv, hvnot⟩ := hns
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvnot
    by_cases hv2 : v = g1 2
    · have hv3 : v ≠ g1 3 := by rw [hv2]; intro h; have := congrArg Prod.snd h; simp [g1] at this
      rw [hG, hcoeff_linear_zero_of_outside hv hvnot.1 hvnot.2 hv3, mul_zero]
    · rw [hF, hcoeff_linear_zero_of_outside hv hvnot.1 hvnot.2 hv2, zero_mul]
  let emb : {q // q ∈ Finset.range (m / d + 1)} ↪ {α : GVar →₀ ℕ // GrothendieckPD.Digits.grade α = m} :=
    ⟨fun q => ⟨mkα q.1, hgrade_mkα q.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp q.2))⟩, by
      intro q₁ q₂ heq
      have hval := congrArg (fun x : {α : GVar →₀ ℕ // GrothendieckPD.Digits.grade α = m} => x.1 (gradeVar d)) heq
      simp only [mkα, Finsupp.add_apply, Finsupp.single_apply, hv1d, ↓reduceIte, zero_add] at hval
      exact Subtype.ext hval⟩
  let finSet : Finset {α : GVar →₀ ℕ // GrothendieckPD.Digits.grade α = m} :=
    (Finset.range (m / d + 1)).attach.map emb
  unfold Hcoef gradedInner
  rw [tsum_eq_sum (s := finSet)]
  · rw [Finset.sum_map]
    exact Finset.sum_attach (Finset.range (m / d + 1))
      (fun q => hcoeff (roundF i) (mkα q) * hcoeff (roundG i) (mkα q))
  · intro ⟨α, hα⟩ hnotin
    by_cases hsupp : α.support ⊆ {gradeVar 1, gradeVar d}
    · exfalso
      apply hnotin
      have hgrade_eq : α (gradeVar 1) + d * α (gradeVar d) = m := by
        rw [← hα]
        unfold GrothendieckPD.Digits.grade
        rw [Finsupp.sum]
        have hsub : ∑ v ∈ α.support, (v.1 : ℕ) * α v =
            ∑ v ∈ ({gradeVar 1, gradeVar d} : Finset GVar), (v.1 : ℕ) * α v := by
          refine Finset.sum_subset hsupp fun w _ hwn => ?_
          rw [Finsupp.notMem_support_iff.mp hwn, mul_zero]
        rw [hsub, Finset.sum_pair hv1d, gradeVar_fst 1 le_rfl, gradeVar_fst d (by omega), one_mul]
      have hqle : α (gradeVar d) ≤ m / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        linarith
      have hαeq : α = mkα (α (gradeVar d)) := by
        ext w
        by_cases hw1 : w = gradeVar 1
        · subst hw1
          simp only [mkα, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hv1d.symm, add_zero]
          omega
        · by_cases hwd : w = gradeVar d
          · subst hwd
            simp only [mkα, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hv1d, zero_add]
          · have hwn : w ∉ α.support := fun hw => by
              have := hsupp hw
              simp [hw1, hwd] at this
            rw [Finsupp.notMem_support_iff.mp hwn]
            simp [mkα, Finsupp.single_apply, Ne.symm hw1, Ne.symm hwd]
      refine Finset.mem_map.mpr ⟨⟨α (gradeVar d), Finset.mem_range.mpr (by omega)⟩,
        Finset.mem_attach _ _, ?_⟩
      exact Subtype.ext hαeq.symm
    · exact hzero_out α hsupp



noncomputable def arcsinCoefLocal (P : Polynomial ℝ) (m : ℕ) : ℝ :=
  (2 / Real.pi) * ∑ k ∈ Finset.range m,
    ((Nat.choose (2 * k) k : ℝ) / ((4 : ℝ) ^ k * (2 * k + 1))) *
      (P ^ (2 * k + 1)).coeff m

noncomputable def cauchyG (a b : ℝ) (z : ℂ) : ℂ :=
  ((2 / Real.pi : ℝ) : ℂ) * ((a : ℂ) + 3 * (b : ℂ) * z ^ 2) *
    (1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2) ^ (-(1 / 2 : ℂ))

noncomputable def cauchyTerm (a b : ℝ) (z : ℂ) (k m : ℕ) : ℂ :=
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3
  ((2 / Real.pi : ℝ) : ℂ) * ((Nat.choose (2 * k) k : ℂ) / ((4 : ℂ) ^ k * (2 * k + 1 : ℂ))) *
    (((m + 1 : ℕ) : ℂ) * (((P ^ (2 * k + 1)).coeff (m + 1) : ℝ) : ℂ) * z ^ m)

lemma ring_choose_succ_field (a : ℂ) (k : ℕ) :
    Ring.choose a (k + 1) = Ring.choose a k * (a - k) / (k + 1 : ℂ) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, Nat.factorial_succ]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma ring_choose_neg_half (k : ℕ) :
    Ring.choose (-(1 / 2 : ℂ)) k * (-1 : ℂ) ^ k = (Nat.choose (2 * k) k : ℂ) / (4 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ring_choose_succ_field (-(1 / 2 : ℂ)) k
    have h2 : (Nat.choose (2 * (k + 1)) (k + 1) : ℂ) * (k + 1 : ℂ) =
        2 * (2 * k + 1 : ℂ) * (Nat.choose (2 * k) k : ℂ) := by
      have hnat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
          2 * (2 * k + 1) * Nat.choose (2 * k) k := by
        have hstep1 : Nat.choose (2 * k + 2) (k + 1) * (k + 1) =
            (2 * k + 2) * Nat.choose (2 * k + 1) k := by
          have := Nat.add_one_mul_choose_eq (2 * k + 1) k; linarith
        have hstep2 : Nat.choose (2 * k + 1) k * (k + 1) =
            (2 * k + 1) * Nat.choose (2 * k) k := by
          have hsymm : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
            simpa [two_mul, add_assoc] using (Nat.choose_symm_add (a := k) (b := k + 1))
          rw [hsymm]
          have := Nat.add_one_mul_choose_eq (2 * k) k; linarith
        have hmul : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) * (k + 1) =
            (2 * (2 * k + 1) * Nat.choose (2 * k) k) * (k + 1) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]
          calc
            Nat.choose (2 * k + 2) (k + 1) * (k + 1) * (k + 1)
                = (2 * k + 2) * (Nat.choose (2 * k + 1) k * (k + 1)) := by
                  rw [hstep1]; ring
            _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [hstep2]
            _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) * (k + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul
      exact_mod_cast hnat
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [h1, pow_succ]
    calc
      Ring.choose (-(1 / 2 : ℂ)) k * (-(1 / 2 : ℂ) - k) / (k + 1 : ℂ) * ((-1 : ℂ) ^ k * -1)
          = (Ring.choose (-(1 / 2 : ℂ)) k * (-1 : ℂ) ^ k) * (2 * k + 1 : ℂ) / (2 * (k + 1 : ℂ)) := by
            field_simp; ring
      _ = ((Nat.choose (2 * k) k : ℂ) / (4 : ℂ) ^ k) * (2 * k + 1 : ℂ) / (2 * (k + 1 : ℂ)) := by
            rw [ih]
      _ = (2 * (2 * k + 1 : ℂ) * (Nat.choose (2 * k) k : ℂ)) / ((4 : ℂ) ^ (k + 1) * (k + 1 : ℂ)) := by
            rw [pow_succ]; field_simp; ring
      _ = ((Nat.choose (2 * (k + 1)) (k + 1) : ℂ) * (k + 1 : ℂ)) / ((4 : ℂ) ^ (k + 1) * (k + 1 : ℂ)) := by
            rw [h2]
      _ = (Nat.choose (2 * (k + 1)) (k + 1) : ℂ) / (4 : ℂ) ^ (k + 1) := by
            field_simp

lemma choose_central_le_four_pow (k : ℕ) : (Nat.choose (2 * k) k : ℝ) ≤ (4 : ℝ) ^ k := by
  have h1 : Nat.choose (2 * k) k ≤ ∑ j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h1
  have h2 : (Nat.choose (2 * k) k : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by exact_mod_cast h1
  simpa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using h2

lemma coeff_binom_pow_le_abs (a b : ℝ) (r m : ℕ) :
    |((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).coeff m| ≤
      ((Polynomial.C |a| * Polynomial.X + Polynomial.C |b| * Polynomial.X ^ 3) ^ r).coeff m := by
  induction r generalizing m with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ r ih =>
    have hcoeff_X3 : ∀ (Q : Polynomial ℝ) (c : ℝ),
        (Q * (Polynomial.C c * Polynomial.X ^ 3)).coeff m =
          if 3 ≤ m then Q.coeff (m - 3) * c else 0 := by
      intro Q c
      rw [← mul_assoc, Polynomial.coeff_mul_X_pow']
      split_ifs
      · rw [Polynomial.coeff_mul_C]
      · rfl
    have hcoeff_X1 : ∀ (Q : Polynomial ℝ) (c : ℝ),
        (Q * (Polynomial.C c * Polynomial.X)).coeff m =
          if 1 ≤ m then Q.coeff (m - 1) * c else 0 := by
      intro Q c
      rw [← mul_assoc]
      cases m with
      | zero => simp
      | succ m => simp [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    rw [pow_succ _ r, pow_succ _ r, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
      hcoeff_X1, hcoeff_X3, hcoeff_X1, hcoeff_X3]
    calc
      |(if 1 ≤ m then ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).coeff (m - 1) * a else 0) +
        (if 3 ≤ m then ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).coeff (m - 3) * b else 0)|
          ≤ |if 1 ≤ m then ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).coeff (m - 1) * a else 0| +
            |if 3 ≤ m then ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).coeff (m - 3) * b else 0| :=
            abs_add_le _ _
      _ ≤ (if 1 ≤ m then ((Polynomial.C |a| * Polynomial.X + Polynomial.C |b| * Polynomial.X ^ 3) ^ r).coeff (m - 1) * |a| else 0) +
          (if 3 ≤ m then ((Polynomial.C |a| * Polynomial.X + Polynomial.C |b| * Polynomial.X ^ 3) ^ r).coeff (m - 3) * |b| else 0) := by
            gcongr
            · split_ifs
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ih (m - 1)) (abs_nonneg _)
              · simp
            · split_ifs
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ih (m - 3)) (abs_nonneg _)
              · simp

lemma coeff_binom_pow_zero_of_lt (a b : ℝ) (r m : ℕ) (hm : m < r) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).coeff m = 0 := by
  have hfac : Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3 =
      Polynomial.X * (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2) := by ring
  rw [hfac, mul_pow, Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hm]

lemma natDegree_binom_le (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3).natDegree ≤ 3 := by
  calc (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3).natDegree
      ≤ max (Polynomial.C a * Polynomial.X).natDegree (Polynomial.C b * Polynomial.X ^ 3).natDegree :=
        Polynomial.natDegree_add_le _ _
    _ ≤ max 1 3 := max_le_max
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    _ = 3 := by norm_num

lemma coeff_binom_pow_zero_of_gt (a b : ℝ) (r m : ℕ) (hm : 3 * r < m) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).coeff m = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hdeg1 := natDegree_binom_le a b
  have hdeg2 : ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) ^ r).natDegree ≤
      r * (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3).natDegree :=
    Polynomial.natDegree_pow_le
  nlinarith

lemma cauchy_g_diff_and_sphere (a b R η M : ℝ)
    (ha : 0 < a) (hb : b < 0) (hR : 1 < R) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hBR : (-b) * R ^ 2 ≤ a)
    (hη_bound : ∀ u : ℝ, 0 ≤ u → u ≤ R → u * (a + 3 * (-b) * R ^ 2 - 4 * (-b) * u ^ 2) ≤ η)
    (hMbound : (2 / 3) * (a + 3 * (-b) * R ^ 2) / Real.sqrt (1 - η ^ 2) ≤ M) :
    DiffContOnCl ℂ (cauchyG a b) (Metric.ball 0 R) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖cauchyG a b z‖ ≤ M := by
  let B : ℝ := -b
  have hB : 0 < B := by dsimp [B]; linarith
  have hdelta : 0 < 1 - η ^ 2 := by nlinarith
  have hre_bound : ∀ z : ℂ, ‖z‖ ≤ R → 1 - η ^ 2 ≤ (1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2).re := by
    intro z hz
    set x : ℝ := z.re
    set y : ℝ := z.im
    have hxy : x ^ 2 + y ^ 2 ≤ R ^ 2 := by
      have hnsq : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg z]
    set r2 : ℝ := x ^ 2 + y ^ 2
    have hPre : ((a : ℂ) * z + (b : ℂ) * z ^ 3).re = x * (a + B * (3 * r2 - 4 * x ^ 2)) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, pow_succ, pow_zero, one_mul, Complex.mul_im, B, r2, x, y]
      ring
    have hre1 : (1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2).re =
        1 - (((a : ℂ) * z + (b : ℂ) * z ^ 3).re) ^ 2 + (((a : ℂ) * z + (b : ℂ) * z ^ 3).im) ^ 2 := by
      simp only [Complex.sub_re, Complex.one_re, sq, Complex.mul_re]
      ring
    have hfac_nonneg : 0 ≤ a + B * (3 * r2 - 4 * x ^ 2) := by
      have h1 : x ^ 2 ≤ r2 := by dsimp [r2]; nlinarith
      nlinarith
    have habs_Pre : |((a : ℂ) * z + (b : ℂ) * z ^ 3).re| ≤ η := by
      rw [hPre, abs_mul, abs_of_nonneg hfac_nonneg]
      set u : ℝ := |x|
      have hu0' : 0 ≤ u := abs_nonneg x
      have hu2 : x ^ 2 = u ^ 2 := (sq_abs x).symm
      have huR : u ≤ R := by nlinarith [sq_nonneg y]
      rw [hu2]
      have h1 : u * (a + B * (3 * r2 - 4 * u ^ 2)) ≤ u * (a + 3 * B * R ^ 2 - 4 * B * u ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hu0'
      have h2 : u * (a + 3 * B * R ^ 2 - 4 * B * u ^ 2) ≤ η := hη_bound u hu0' huR
      linarith
    have hsq_le : (((a : ℂ) * z + (b : ℂ) * z ^ 3).re) ^ 2 ≤ η ^ 2 := by
      nlinarith [abs_le.mp habs_Pre]
    nlinarith [sq_nonneg (((a : ℂ) * z + (b : ℂ) * z ^ 3).im)]
  constructor
  · have hdiff_at : ∀ z ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ (cauchyG a b) z := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hre_pos : 0 < (1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2).re := by
        linarith [hre_bound z hz]
      have hslit : 1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2 ∈ Complex.slitPlane := Or.inl hre_pos
      have hPdiff : DifferentiableAt ℂ (fun w : ℂ => 1 - ((a : ℂ) * w + (b : ℂ) * w ^ 3) ^ 2) z := by
        fun_prop
      have hcpow := hPdiff.cpow_const hslit (c := -(1 / 2 : ℂ))
      have hlin : DifferentiableAt ℂ (fun w : ℂ => ((2 / Real.pi : ℝ) : ℂ) * ((a : ℂ) + 3 * (b : ℂ) * w ^ 2)) z := by
        fun_prop
      exact hlin.mul hcpow
    exact ⟨fun z hz => (hdiff_at z (Metric.ball_subset_closedBall hz)).differentiableWithinAt,
      fun z hz => by
        rw [closure_ball (0 : ℂ) (by linarith)] at hz
        exact (hdiff_at z hz).continuousAt.continuousWithinAt⟩
  · intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hre_le : 1 - η ^ 2 ≤ (1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2).re := hre_bound z hz.le
    have hre_pos : 0 < (1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2).re := by linarith
    have hw_ne : 1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2 ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hre_pos; linarith
    have hw_norm_ge : 1 - η ^ 2 ≤ ‖1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2‖ :=
      hre_le.trans (Complex.re_le_norm _)
    have hcpow_norm : ‖(1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤
        (Real.sqrt (1 - η ^ 2))⁻¹ := by
      rw [Complex.norm_cpow_of_ne_zero hw_ne]
      have him : (-(1 / 2 : ℂ)).im = 0 := by simp
      have hre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
      rw [him, mul_zero, Real.exp_zero, div_one, hre, Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hdelta) (Real.sqrt_le_sqrt hw_norm_ge)
    have hderiv_norm : ‖(a : ℂ) + 3 * (b : ℂ) * z ^ 2‖ ≤ a + 3 * B * R ^ 2 := by
      calc ‖(a : ℂ) + 3 * (b : ℂ) * z ^ 2‖
          ≤ ‖(a : ℂ)‖ + ‖3 * (b : ℂ) * z ^ 2‖ := norm_add_le _ _
        _ = |a| + 3 * |b| * ‖z‖ ^ 2 := by
            simp [Complex.norm_real, Real.norm_eq_abs, norm_pow]
        _ = a + 3 * B * R ^ 2 := by
            rw [abs_of_pos ha, abs_of_neg hb, hz]
    have h2pi : ‖((2 / Real.pi : ℝ) : ℂ)‖ ≤ 2 / 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
    calc ‖cauchyG a b z‖
        = ‖((2 / Real.pi : ℝ) : ℂ)‖ * ‖(a : ℂ) + 3 * (b : ℂ) * z ^ 2‖ *
            ‖(1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2) ^ (-(1 / 2 : ℂ))‖ := by
          simp only [cauchyG, norm_mul]
      _ ≤ (2 / 3) * (a + 3 * B * R ^ 2) * (Real.sqrt (1 - η ^ 2))⁻¹ := by gcongr
      _ = (2 / 3) * (a + 3 * (-b) * R ^ 2) / Real.sqrt (1 - η ^ 2) := by
          simp only [B, div_eq_mul_inv]
      _ ≤ M := hMbound

lemma cauchyTerm_row_eq (a b : ℝ) (z : ℂ) (k : ℕ) :
    ∑' m : ℕ, cauchyTerm a b z k m =
      ((2 / Real.pi : ℝ) : ℂ) * ((Nat.choose (2 * k) k : ℂ) / (4 : ℂ) ^ k) *
        ((a : ℂ) + 3 * (b : ℂ) * z ^ 2) * ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ (2 * k) := by
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3
  rw [tsum_eq_sum (s := Finset.range (3 * (2 * k + 1)))]
  · let Q : Polynomial ℂ := (P ^ (2 * k + 1)).map (algebraMap ℝ ℂ)
    have hderiv : (Polynomial.derivative Q).eval z =
        ∑ m ∈ Finset.range (3 * (2 * k + 1)),
          ((m + 1 : ℕ) : ℂ) * (((P ^ (2 * k + 1)).coeff (m + 1) : ℝ) : ℂ) * z ^ m := by
      rw [Polynomial.eval_eq_sum_range' (n := 3 * (2 * k + 1))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Q, Polynomial.coeff_derivative, Polynomial.coeff_map, Complex.coe_algebraMap]
        push_cast; ring
      · have hdegQ : Q.natDegree ≤ 3 * (2 * k + 1) := by
          have h1 : Q.natDegree ≤ (P ^ (2 * k + 1)).natDegree := Polynomial.natDegree_map_le
          have h2 : (P ^ (2 * k + 1)).natDegree ≤ (2 * k + 1) * P.natDegree := Polynomial.natDegree_pow_le
          have h3 := natDegree_binom_le a b
          nlinarith
        by_cases hQ0 : Q.natDegree = 0
        · obtain ⟨c0, hc0⟩ := Polynomial.natDegree_eq_zero.mp hQ0
          rw [← hc0, Polynomial.derivative_C, Polynomial.natDegree_zero]; omega
        · exact (Polynomial.natDegree_derivative_lt hQ0).trans_le hdegQ
    have hderiv2 : (Polynomial.derivative Q).eval z =
        (2 * k + 1 : ℂ) * ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ (2 * k) *
          ((a : ℂ) + 3 * (b : ℂ) * z ^ 2) := by
      have hQ : Q = (Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (b : ℂ) * Polynomial.X ^ 3) ^ (2 * k + 1) := by
        simp [Q, P, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul]
      rw [hQ, Polynomial.derivative_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
        Polynomial.derivative_X_pow, mul_one]
      push_cast; ring
    have hsum_eq : ∑ m ∈ Finset.range (3 * (2 * k + 1)), cauchyTerm a b z k m =
        ((2 / Real.pi : ℝ) : ℂ) * ((Nat.choose (2 * k) k : ℂ) / ((4 : ℂ) ^ k * (2 * k + 1 : ℂ))) *
          (Polynomial.derivative Q).eval z := by
      rw [hderiv, Finset.mul_sum]; rfl
    rw [hsum_eq, hderiv2]
    have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
    field_simp
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    have hc0 := coeff_binom_pow_zero_of_gt a b (2 * k + 1) (m + 1) (by omega)
    simp [cauchyTerm, hc0]

lemma cauchyTerm_col_eq (a b : ℝ) (z : ℂ) (m : ℕ) :
    ∑' k : ℕ, cauchyTerm a b z k m =
      z ^ m * (((m + 1 : ℕ) : ℂ) *
        (arcsinCoefLocal (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) (m + 1) : ℂ)) := by
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · dsimp [cauchyTerm, arcsinCoefLocal]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hc0 := coeff_binom_pow_zero_of_lt a b (2 * k + 1) (m + 1) (by omega)
    simp [cauchyTerm, hc0]

lemma cauchyTerm_summable_norm (a b : ℝ) (hab : |a| + |b| ≤ 1) (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Summable (fun p : ℕ × ℕ => ‖cauchyTerm a b z p.1 p.2‖) := by
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3
  let Pabs : Polynomial ℝ := Polynomial.C |a| * Polynomial.X + Polynomial.C |b| * Polynomial.X ^ 3
  have hrow_norm_sum : ∀ k : ℕ, Summable (fun m => ‖cauchyTerm a b z k m‖) := by
    intro k
    refine summable_of_ne_finset_zero (s := Finset.range (3 * (2 * k + 1))) fun m hm => ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hc0 := coeff_binom_pow_zero_of_gt a b (2 * k + 1) (m + 1) (by omega)
    simp [cauchyTerm, hc0]
  have hrow_norm_le : ∀ k : ℕ, ∑' m : ℕ, ‖cauchyTerm a b z k m‖ ≤
      (2 / Real.pi) * (|a| + 3 * |b| * (1 / 2) ^ 2) * (1 / 4 : ℝ) ^ k := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (3 * (2 * k + 1)))]
    · have hterm_le : ∀ m ∈ Finset.range (3 * (2 * k + 1)), ‖cauchyTerm a b z k m‖ ≤
          (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / ((4 : ℝ) ^ k * (2 * k + 1))) *
            (((m + 1 : ℕ) : ℝ) * (Pabs ^ (2 * k + 1)).coeff (m + 1) * (1 / 2 : ℝ) ^ m) := by
        intro m _
        have hnormF : ‖cauchyTerm a b z k m‖ =
            (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / ((4 : ℝ) ^ k * (2 * k + 1))) *
              (((m + 1 : ℕ) : ℝ) * |(P ^ (2 * k + 1)).coeff (m + 1)| * ‖z‖ ^ m) := by
          simp only [cauchyTerm, norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
            norm_pow, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h4c : ‖(4 : ℂ)‖ = 4 := by norm_num
          have h2kc : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
            have : (2 * (k : ℂ) + 1) = (((2 * k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            push_cast; ring
          rw [h4c, h2kc]
        rw [hnormF]
        have hc_le := coeff_binom_pow_le_abs a b (2 * k + 1) (m + 1)
        have hz_le : ‖z‖ ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg _) hz.le m
        have hfac_nn : 0 ≤ (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / ((4 : ℝ) ^ k * (2 * k + 1))) := by positivity
        have hcoeff_nn : 0 ≤ (Pabs ^ (2 * k + 1)).coeff (m + 1) := le_trans (abs_nonneg _) hc_le
        have hm1_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        gcongr
      have hderiv_abs : ∑ m ∈ Finset.range (3 * (2 * k + 1)),
          ((m + 1 : ℕ) : ℝ) * (Pabs ^ (2 * k + 1)).coeff (m + 1) * (1 / 2 : ℝ) ^ m =
          (2 * k + 1 : ℝ) * (|a| * (1 / 2) + |b| * (1 / 2) ^ 3) ^ (2 * k) *
            (|a| + 3 * |b| * (1 / 2) ^ 2) := by
        have h1 : (Polynomial.derivative (Pabs ^ (2 * k + 1))).eval (1 / 2 : ℝ) =
            ∑ m ∈ Finset.range (3 * (2 * k + 1)),
              ((m + 1 : ℕ) : ℝ) * (Pabs ^ (2 * k + 1)).coeff (m + 1) * (1 / 2 : ℝ) ^ m := by
          rw [Polynomial.eval_eq_sum_range' (n := 3 * (2 * k + 1))]
          · refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_derivative]; push_cast; ring
          · have hdegQ : (Pabs ^ (2 * k + 1)).natDegree ≤ 3 * (2 * k + 1) := by
              have h2 : (Pabs ^ (2 * k + 1)).natDegree ≤ (2 * k + 1) * Pabs.natDegree := Polynomial.natDegree_pow_le
              have h3 := natDegree_binom_le |a| |b|
              nlinarith
            by_cases hQ0 : (Pabs ^ (2 * k + 1)).natDegree = 0
            · obtain ⟨c0, hc0⟩ := Polynomial.natDegree_eq_zero.mp hQ0
              rw [← hc0, Polynomial.derivative_C, Polynomial.natDegree_zero]; omega
            · exact (Polynomial.natDegree_derivative_lt hQ0).trans_le hdegQ
        rw [← h1, Polynomial.derivative_pow]
        simp only [Pabs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
          Polynomial.derivative_X_pow, mul_one]
        push_cast; ring
      calc
        ∑ m ∈ Finset.range (3 * (2 * k + 1)), ‖cauchyTerm a b z k m‖
            ≤ ∑ m ∈ Finset.range (3 * (2 * k + 1)),
                (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / ((4 : ℝ) ^ k * (2 * k + 1))) *
                  (((m + 1 : ℕ) : ℝ) * (Pabs ^ (2 * k + 1)).coeff (m + 1) * (1 / 2 : ℝ) ^ m) :=
              Finset.sum_le_sum hterm_le
        _ = (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / ((4 : ℝ) ^ k * (2 * k + 1))) *
              ((2 * k + 1 : ℝ) * (|a| * (1 / 2) + |b| * (1 / 2) ^ 3) ^ (2 * k) *
                (|a| + 3 * |b| * (1 / 2) ^ 2)) := by
              rw [← Finset.mul_sum, hderiv_abs]
        _ = (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) *
              (|a| * (1 / 2) + |b| * (1 / 2) ^ 3) ^ (2 * k) *
              (|a| + 3 * |b| * (1 / 2) ^ 2) := by
              have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
              field_simp
        _ ≤ (2 / Real.pi) * 1 * ((1 / 2 : ℝ) ^ (2 * k)) * (|a| + 3 * |b| * (1 / 2) ^ 2) := by
              have hc1 : (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k ≤ 1 :=
                (div_le_one (by positivity)).mpr (choose_central_le_four_pow k)
              have hp1 : |a| * (1 / 2) + |b| * (1 / 2) ^ 3 ≤ 1 / 2 := by nlinarith [abs_nonneg a, abs_nonneg b]
              have hp2 : (|a| * (1 / 2) + |b| * (1 / 2) ^ 3) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
                pow_le_pow_left₀ (by positivity) hp1 (2 * k)
              gcongr
        _ = (2 / Real.pi) * (|a| + 3 * |b| * (1 / 2) ^ 2) * (1 / 4 : ℝ) ^ k := by
              rw [pow_mul]; norm_num; ring
    · intro m hm
      simp only [Finset.mem_range, not_lt] at hm
      have hc0 := coeff_binom_pow_zero_of_gt a b (2 * k + 1) (m + 1) (by omega)
      simp [cauchyTerm, hc0]
  have hgeom : Summable (fun k : ℕ => (2 / Real.pi) * (|a| + 3 * |b| * (1 / 2) ^ 2) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have houter : Summable (fun k : ℕ => ∑' m : ℕ, ‖cauchyTerm a b z k m‖) :=
    hgeom.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) hrow_norm_le
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow_norm_sum, houter⟩

lemma summable_swap_norm {f : ℕ → ℕ → ℂ} (hf : Summable fun p : ℕ × ℕ => ‖f p.1 p.2‖) :
    Summable (fun m : ℕ => ∑' k : ℕ, f k m) := by
  have hswap : Summable (fun p : ℕ × ℕ => ‖f p.2 p.1‖) := by
    have h1 := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hf
    exact h1
  have hmp := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖f p.2 p.1‖)
    (fun _ => norm_nonneg _)).mp hswap
  exact Summable.of_norm_bounded hmp.2 fun m => norm_tsum_le_tsum_norm (hmp.1 m)

lemma cauchy_g_hasSum (a b : ℝ) (hab : |a| + |b| ≤ 1) (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    let P : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3
    HasSum (fun m : ℕ => z ^ m * (((m + 1 : ℕ) : ℂ) * (arcsinCoefLocal P (m + 1) : ℂ)))
      (cauchyG a b z) := by
  intro P
  have hPz_norm : ‖(a : ℂ) * z + (b : ℂ) * z ^ 3‖ ≤ 1 / 2 := by
    have hz1 : ‖z‖ ≤ 1 := by linarith
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hz3 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    calc ‖(a : ℂ) * z + (b : ℂ) * z ^ 3‖
        ≤ ‖(a : ℂ) * z‖ + ‖(b : ℂ) * z ^ 3‖ := norm_add_le _ _
      _ = |a| * ‖z‖ + |b| * ‖z‖ ^ 3 := by
          simp [Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ |a| * (1 / 2) + |b| * (1 / 2) := by nlinarith [abs_nonneg a, abs_nonneg b]
      _ = (|a| + |b|) * (1 / 2) := by ring
      _ ≤ 1 * (1 / 2) := by nlinarith
      _ = 1 / 2 := one_mul _
  have hw_lt : ‖-((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]
    nlinarith [norm_nonneg ((a : ℂ) * z + (b : ℂ) * z ^ 3)]
  have hbin := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℂ))).hasSum
    (y := -((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2) (by
      simp only [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
      exact hw_lt)
  have hbin_mul : HasSum
      (fun k => ((2 / Real.pi : ℝ) : ℂ) * ((Nat.choose (2 * k) k : ℂ) / (4 : ℂ) ^ k) *
        ((a : ℂ) + 3 * (b : ℂ) * z ^ 2) * ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ (2 * k))
      (cauchyG a b z) := by
    have h1 := hbin.mul_left (((2 / Real.pi : ℝ) : ℂ) * ((a : ℂ) + 3 * (b : ℂ) * z ^ 2))
    have hsub : 1 + -((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2 = 1 - ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2 := by ring
    rw [zero_add, hsub] at h1
    refine h1.congr_fun fun k => ?_
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    have hpow : (-((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ 2) ^ k =
        (-1 : ℂ) ^ k * ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ (2 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hpow]
    have hrc := ring_choose_neg_half k
    symm
    calc
      ((2 / Real.pi : ℝ) : ℂ) * ((a : ℂ) + 3 * (b : ℂ) * z ^ 2) *
          (Ring.choose (-(1 / 2 : ℂ)) k * ((-1 : ℂ) ^ k * ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ (2 * k)))
          = ((2 / Real.pi : ℝ) : ℂ) * (Ring.choose (-(1 / 2 : ℂ)) k * (-1 : ℂ) ^ k) *
            ((a : ℂ) + 3 * (b : ℂ) * z ^ 2) * ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ (2 * k) := by ring
      _ = ((2 / Real.pi : ℝ) : ℂ) * ((Nat.choose (2 * k) k : ℂ) / (4 : ℂ) ^ k) *
            ((a : ℂ) + 3 * (b : ℂ) * z ^ 2) * ((a : ℂ) * z + (b : ℂ) * z ^ 3) ^ (2 * k) := by
          rw [hrc]
  have hF_norm := cauchyTerm_summable_norm a b hab z hz
  have hF_summable : Summable (Function.uncurry (cauchyTerm a b z)) := hF_norm.of_norm
  have hcomm : ∑' m : ℕ, z ^ m * (((m + 1 : ℕ) : ℂ) * (arcsinCoefLocal P (m + 1) : ℂ)) =
      cauchyG a b z := by
    calc ∑' m : ℕ, z ^ m * (((m + 1 : ℕ) : ℂ) * (arcsinCoefLocal P (m + 1) : ℂ))
        = ∑' m : ℕ, ∑' k : ℕ, cauchyTerm a b z k m := by simp_rw [cauchyTerm_col_eq]; rfl
      _ = ∑' k : ℕ, ∑' m : ℕ, cauchyTerm a b z k m := hF_summable.tsum_comm
      _ = cauchyG a b z := by simp_rw [cauchyTerm_row_eq]; exact hbin_mul.tsum_eq
  have hmsum : Summable (fun m : ℕ => z ^ m * (((m + 1 : ℕ) : ℂ) * (arcsinCoefLocal P (m + 1) : ℂ))) := by
    have h1 := summable_swap_norm hF_norm
    simpa only [cauchyTerm_col_eq] using h1
  rw [← hcomm]
  exact hmsum.hasSum

lemma cauchy_bound_binom (a b R η M : ℝ)
    (ha : 0 < a) (hb : b < 0) (hab : |a| + |b| ≤ 1)
    (hR : 1 < R) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hBR : (-b) * R ^ 2 ≤ a)
    (hη_bound : ∀ u : ℝ, 0 ≤ u → u ≤ R → u * (a + 3 * (-b) * R ^ 2 - 4 * (-b) * u ^ 2) ≤ η)
    (hMbound : (2 / 3) * (a + 3 * (-b) * R ^ 2) / Real.sqrt (1 - η ^ 2) ≤ M) :
    ∀ m : ℕ, 1 ≤ m →
      |arcsinCoefLocal (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3) m| ≤
        M / R ^ (m - 1) := by
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 3
  let c : ℕ → ℂ := fun m => ((m + 1 : ℕ) : ℂ) * (arcsinCoefLocal P (m + 1) : ℂ)
  let ps : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let r14 : NNReal := ⟨1 / 4, by norm_num⟩
  rcases cauchy_g_diff_and_sphere a b R η M ha hb hR hη0 hη1 hBR hη_bound hMbound with ⟨hdiff, hsphere⟩
  have hps_rad : (r14 : ENNReal) ≤ ps.radius := by
    have hsum14 : Summable (fun m : ℕ => ((1 / 4 : ℂ)) ^ m * c m) :=
      (cauchy_g_hasSum a b hab (1 / 4 : ℂ) (by norm_num)).summable
    have htend : Filter.Tendsto (fun m : ℕ => ‖((1 / 4 : ℂ)) ^ m * c m‖) Filter.atTop (nhds 0) := by
      simpa using hsum14.tendsto_atTop_zero.norm
    have h1 : ∀ᶠ m in Filter.atTop, ‖((1 / 4 : ℂ)) ^ m * c m‖ < 1 :=
      htend.eventually (gt_mem_nhds (by norm_num))
    rw [Filter.eventually_atTop] at h1
    obtain ⟨N, hN⟩ := h1
    let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖((1 / 4 : ℂ)) ^ k * c k‖
    refine ps.le_radius_of_bound C (r := r14) fun m => ?_
    have hm_le : ‖((1 / 4 : ℂ)) ^ m * c m‖ ≤ C := by
      by_cases hmN : m < N
      · have hle : ‖((1 / 4 : ℂ)) ^ m * c m‖ ≤ ∑ k ∈ Finset.range N, ‖((1 / 4 : ℂ)) ^ k * c k‖ :=
          Finset.single_le_sum (f := fun k => ‖((1 / 4 : ℂ)) ^ k * c k‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hmN)
        dsimp [C]; linarith
      · have hlt := hN m (not_lt.mp hmN)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖((1 / 4 : ℂ)) ^ k * c k‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        dsimp [C]; linarith
    have hnorm : ‖ps m‖ * (r14 : ℝ) ^ m = ‖((1 / 4 : ℂ)) ^ m * c m‖ := by
      rw [show (r14 : ℝ) = 1 / 4 from rfl,
        show ‖ps m‖ = ‖c m‖ from FormalMultilinearSeries.ofScalars_norm ℂ c m,
        norm_mul (((1 / 4 : ℂ)) ^ m) (c m), norm_pow,
        show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, mul_comm]
    rw [hnorm]
    exact hm_le
  have hfps : HasFPowerSeriesOnBall (cauchyG a b) ps 0 (r14 : ENNReal) := by
    refine ⟨hps_rad, ENNReal.coe_pos.mpr (by change (0 : ℝ) < 1 / 4; norm_num), fun {y} hy => ?_⟩
    have hy' : ‖y‖ < 1 / 2 := by
      simp only [Metric.mem_eball, edist_zero_right] at hy
      have hlt : ‖y‖ < 1 / 4 := by
        have hr : (r14 : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; rfl
        rw [← ofReal_norm, hr, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hy
        exact hy
      linarith
    have h1 := cauchy_g_hasSum a b hab y hy'
    rw [zero_add]
    refine h1.congr_fun fun m => ?_
    simp only [ps, FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars, c]
    ring
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hfact := hfps.factorial_smul (n := n) (1 : ℂ)
  simp only [ps, FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow, one_mul, smul_eq_mul, nsmul_eq_mul,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  have hnorm_deriv : ‖iteratedDeriv n (cauchyG a b) 0‖ =
      (n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) * |arcsinCoefLocal P (n + 1)| := by
    rw [← hfact]
    simp only [c, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by linarith : 0 < R) hdiff hsphere
  rw [hnorm_deriv] at hcauchy
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hle1 : ((n + 1 : ℕ) : ℝ) * |arcsinCoefLocal P (n + 1)| ≤ M / R ^ n := by
    have : (n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) * |arcsinCoefLocal P (n + 1)|) ≤
        (n.factorial : ℝ) * (M / R ^ n) := by
      calc (n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) * |arcsinCoefLocal P (n + 1)|)
          = (n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) * |arcsinCoefLocal P (n + 1)| := by ring
        _ ≤ (n.factorial : ℝ) * M / R ^ n := hcauchy
        _ = (n.factorial : ℝ) * (M / R ^ n) := by ring
    exact le_of_mul_le_mul_left this hfac_pos
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have habs_nn : 0 ≤ |arcsinCoefLocal P (n + 1)| := abs_nonneg _
  have hle2 : |arcsinCoefLocal P (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) * |arcsinCoefLocal P (n + 1)| :=
    le_mul_of_one_le_left habs_nn hn1
  exact hle2.trans hle1



/-- Exact formula `Hcoef i m = arcsinCoefLocal (a X + b X^d) m` for any binomial linear threshold `i ≥ 17`. -/
lemma Hcoef_eq_arcsinCoefLocal {i d : ℕ} (hi : 17 ≤ i) (hd : d ∈ tableDegrees) (hd2 : 2 ≤ d)
    (hzero : ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ d → pcoef i m = 0)
    (hsum_le : |pcoef i 1| + |pcoef i d| ≤ 1)
    (m : ℕ) :
    Hcoef i m =
      arcsinCoefLocal (Polynomial.C (pcoef i 1) * Polynomial.X + Polynomial.C (pcoef i d) * Polynomial.X ^ d) m := by
  rw [Hcoef_eq_sum_q hi hd hd2 hzero m]
  rcases roundFG_binom hi hd hd2 hzero with ⟨hF, hG⟩
  set a : ℝ := pcoef i 1
  set b : ℝ := pcoef i d
  set c : ℝ := 1 - (|a| + |b|)
  have hc0 : 0 ≤ c := by linarith
  have harc : arcsinCoefLocal (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) m =
      ∑ q ∈ Finset.range (m / d + 1), ∑ k ∈ Finset.range m,
        (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
          if (m - d * q) + q = 2 * k + 1 then
            (Nat.choose (2 * k + 1) q : ℝ) * a ^ (m - d * q) * b ^ q
          else 0 := by
    unfold arcsinCoefLocal
    rw [Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range m,
        (2 / Real.pi) * (((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
          ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ (2 * k + 1)).coeff m) =
        ∑ q ∈ Finset.range (m / d + 1),
          (2 / Real.pi) * ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
            if (m - d * q) + q = 2 * k + 1 then
              (Nat.choose (2 * k + 1) q : ℝ) * a ^ (m - d * q) * b ^ q
            else 0 := by
      intro k _
      rw [binom_pow_coeff_eq_sum_q a b d m k hd2, ← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  rw [harc]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqle : q ≤ m / d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hdj : d * q ≤ m := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hqle
    linarith
  rw [hF, hG]
  change hcoeff _ (Finsupp.single (gradeVar 1) (m - d * q) + Finsupp.single (gradeVar d) q) *
    hcoeff _ (Finsupp.single (gradeVar 1) (m - d * q) + Finsupp.single (gradeVar d) q) = _
  rw [pair_hcoeff_prod_val hd2 hc0 (by dsimp only [c]; ring)]
  set p := m - d * q
  have hpq_le : p + q ≤ m := by
    have : q ≤ d * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  by_cases hev : Even (p + q)
  · simp only [hev, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hcond : p + q = 2 * k + 1
    · exfalso
      have : Odd (p + q) := ⟨k, hcond⟩
      exact (Nat.not_even_iff_odd.mpr this) hev
    · simp [hcond]
  · simp only [hev, ↓reduceIte]
    have hodd : Odd (p + q) := Nat.not_even_iff_odd.mp hev
    obtain ⟨k0, hk0⟩ := hodd
    have hk0_eq : (p + q - 1) / 2 = k0 := by omega
    have hk0_mem : k0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [hk0_eq, Finset.sum_eq_single k0]
    · simp only [hk0, ↓reduceIte]
    · intro k _ hkne
      have hne : p + q ≠ 2 * k + 1 := by omega
      simp [hne]
    · intro hnot; exact absurd hk0_mem hnot

lemma cauchy_tail_of_cubic {i : ℕ} {R η M Bnd : ℝ}
    (hi : 17 ≤ i)
    (hzero : ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ 3 → pcoef i m = 0)
    (ha : 0 < pcoef i 1) (hb : pcoef i 3 < 0)
    (hab : |pcoef i 1| + |pcoef i 3| ≤ 1)
    (hR : 1 < R) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hBR : (-pcoef i 3) * R ^ 2 ≤ pcoef i 1)
    (hη_bound : ∀ u : ℝ, 0 ≤ u → u ≤ R →
      u * (pcoef i 1 + 3 * (-pcoef i 3) * R ^ 2 - 4 * (-pcoef i 3) * u ^ 2) ≤ η)
    (hMbound : (2 / 3) * (pcoef i 1 + 3 * (-pcoef i 3) * R ^ 2) / Real.sqrt (1 - η ^ 2) ≤ M)
    (htail : (M / R ^ 681) * (1 - R⁻¹)⁻¹ < Bnd) :
    (Summable fun k => |Hcoef i (k + 682)|) ∧
      (∑' k, |Hcoef i (k + 682)|) < Bnd := by
  have hR_pos : 0 < R := by linarith
  have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hinv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  have hterm : ∀ k : ℕ, |Hcoef i (k + 682)| ≤ (M / R ^ 681) * (R⁻¹) ^ k := by
    intro k
    rw [Hcoef_eq_arcsinCoefLocal hi (d := 3) (by decide) (by omega) hzero hab (k + 682)]
    have hbnd := cauchy_bound_binom (pcoef i 1) (pcoef i 3) R η M ha hb hab hR hη0 hη1 hBR hη_bound hMbound
      (k + 682) (by omega)
    have hpow : M / R ^ (k + 682 - 1) = (M / R ^ 681) * (R⁻¹) ^ k := by
      rw [show k + 682 - 1 = 681 + k by omega, pow_add, inv_pow]
      field_simp
    rwa [hpow] at hbnd
  have hgeom : Summable (fun k : ℕ => (M / R ^ 681) * (R⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _
  have hsum : Summable (fun k : ℕ => |Hcoef i (k + 682)|) :=
    hgeom.of_nonneg_of_le (fun _ => abs_nonneg _) hterm
  refine ⟨hsum, ?_⟩
  calc
    ∑' k : ℕ, |Hcoef i (k + 682)|
        ≤ ∑' k : ℕ, (M / R ^ 681) * (R⁻¹) ^ k := hsum.tsum_le_tsum hterm hgeom
    _ = (M / R ^ 681) * ∑' k : ℕ, (R⁻¹) ^ k := tsum_mul_left
    _ = (M / R ^ 681) * (1 - R⁻¹)⁻¹ := by rw [tsum_geometric_of_lt_one hinv_nn hinv_lt]
    _ < Bnd := htail

lemma zero_d3 (i : ℕ) (h : ∀ m ≤ 15, m ≠ 1 → m ≠ 3 → pcoef i m = 0) :
    ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ 3 → pcoef i m = 0 := by
  intro m hm h1 h3
  have hall : ∀ k ∈ tableDegrees, k ≤ 15 := by decide
  exact h m (hall m hm) h1 h3

lemma tail_17 :
    (Summable fun k => |Hcoef 17 (k + 682)|) ∧
      (∑' k, |Hcoef 17 (k + 682)|) < (6.982e-54 : ℝ) := by
  have hp1 : pcoef 17 1 = (8859999999999999 / 10000000000000000 : ℝ) := by unfold pcoef; norm_num
  have hp3 : pcoef 17 3 = (-1140000000000001 / 10000000000000000 : ℝ) := by unfold pcoef; norm_num
  refine cauchy_tail_of_cubic (R := 63 / 50) (η := 98 / 100) (M := 5) (by omega)
    (zero_d3 17 fun m hm h1 h3 => by
      match m with
      | 1 => exact absurd rfl h1
      | 3 => exact absurd rfl h3
      | 0 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | _ + 16 => omega)
    (by rw [hp1]; norm_num) (by rw [hp3]; norm_num) (by rw [hp1, hp3]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hp1, hp3]; norm_num) ?_ ?_ ?_
  · intro u hu0 _
    rw [hp1, hp3]
    have hcub : 0 ≤ 4 * (1140000000000001 / 10000000000000000 : ℝ) *
        (u - 1023 / 1000) ^ 2 * (u + 2 * (1023 / 1000)) := by positivity
    nlinarith
  · rw [hp1, hp3, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (2 / 3 * (8859999999999999 / 10000000000000000 +
        3 * -(-1140000000000001 / 10000000000000000) * (63 / 50 : ℝ) ^ 2)) ^ 2 ≤
        5 ^ 2 * (1 - (98 / 100 : ℝ) ^ 2) := by norm_num
    have hsq' : (5 * Real.sqrt (1 - (98 / 100 : ℝ) ^ 2)) ^ 2 = 5 ^ 2 * (1 - (98 / 100 : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sqrt_nonneg (1 - (98 / 100 : ℝ) ^ 2)]
  · have h10 : (10 : ℝ) ≤ (63 / 50 : ℝ) ^ 10 := by norm_num
    have h680 : (10 : ℝ) ^ 68 ≤ (63 / 50 : ℝ) ^ 680 := by
      calc (10 : ℝ) ^ 68 ≤ ((63 / 50 : ℝ) ^ 10) ^ 68 := pow_le_pow_left₀ (by norm_num) h10 68
        _ = (63 / 50 : ℝ) ^ 680 := by rw [← pow_mul]
    have h681 : (10 : ℝ) ^ 68 ≤ (63 / 50 : ℝ) ^ 681 := by
      rw [pow_succ (63 / 50 : ℝ) 680]
      exact h680.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    have hdiv : (5 : ℝ) / (63 / 50 : ℝ) ^ 681 ≤ 5 / (10 : ℝ) ^ 68 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h681
    have hinv : (1 - (63 / 50 : ℝ)⁻¹)⁻¹ = 63 / 13 := by norm_num
    rw [hinv]
    calc (5 : ℝ) / (63 / 50 : ℝ) ^ 681 * (63 / 13)
        ≤ (5 / (10 : ℝ) ^ 68) * (63 / 13) := mul_le_mul_of_nonneg_right hdiv (by norm_num)
      _ < (6.982e-54 : ℝ) := by norm_num

lemma tail_18 :
    (Summable fun k => |Hcoef 18 (k + 682)|) ∧
      (∑' k, |Hcoef 18 (k + 682)|) < (1.223e-13 : ℝ) := by
  have hp1 : pcoef 18 1 = (240000000000000000 / 250000000000000009 : ℝ) := by unfold pcoef; norm_num
  have hp3 : pcoef 18 3 = (-10000000000000009 / 250000000000000009 : ℝ) := by unfold pcoef; norm_num
  refine cauchy_tail_of_cubic (R := 53 / 50) (η := 98 / 100) (M := 4) (by omega)
    (zero_d3 18 fun m hm h1 h3 => by
      match m with
      | 1 => exact absurd rfl h1
      | 3 => exact absurd rfl h3
      | 0 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | _ + 16 => omega)
    (by rw [hp1]; norm_num) (by rw [hp3]; norm_num) (by rw [hp1, hp3]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hp1, hp3]; norm_num) ?_ ?_ ?_
  · intro u _hu0 huR
    rw [hp1, hp3]
    set a : ℝ := 240000000000000000 / 250000000000000009
    set B : ℝ := 10000000000000009 / 250000000000000009
    have hB : 0 < B := by dsimp [B]; norm_num
    have hR : (0 : ℝ) ≤ 53 / 50 - u := by linarith
    have hfac : 0 ≤ a - B * ((53 / 50 : ℝ) ^ 2 + 4 * (53 / 50) * u + 4 * u ^ 2) := by
      have h1 : u ^ 2 ≤ (53 / 50 : ℝ) ^ 2 := by nlinarith
      have h2 : (53 / 50 : ℝ) * u ≤ (53 / 50 : ℝ) ^ 2 := by nlinarith
      have h3 : a - 9 * B * (53 / 50 : ℝ) ^ 2 ≥ 0 := by dsimp [a, B]; norm_num
      nlinarith
    have hdiff : 0 ≤ (53 / 50 - u) * (a - B * ((53 / 50 : ℝ) ^ 2 + 4 * (53 / 50) * u + 4 * u ^ 2)) :=
      mul_nonneg hR hfac
    have hend : (53 / 50 : ℝ) * (a - B * (53 / 50 : ℝ) ^ 2) ≤ 98 / 100 := by dsimp [a, B]; norm_num
    nlinarith
  · rw [hp1, hp3, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (2 / 3 * (240000000000000000 / 250000000000000009 +
        3 * -(-10000000000000009 / 250000000000000009) * (53 / 50 : ℝ) ^ 2)) ^ 2 ≤
        4 ^ 2 * (1 - (98 / 100 : ℝ) ^ 2) := by norm_num
    have hsq' : (4 * Real.sqrt (1 - (98 / 100 : ℝ) ^ 2)) ^ 2 = 4 ^ 2 * (1 - (98 / 100 : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sqrt_nonneg (1 - (98 / 100 : ℝ) ^ 2)]
  · have h40 : (10 : ℝ) ≤ (53 / 50 : ℝ) ^ 40 := by norm_num
    have h680 : (10 : ℝ) ^ 17 ≤ (53 / 50 : ℝ) ^ 680 := by
      calc (10 : ℝ) ^ 17 ≤ ((53 / 50 : ℝ) ^ 40) ^ 17 := pow_le_pow_left₀ (by norm_num) h40 17
        _ = (53 / 50 : ℝ) ^ 680 := by rw [← pow_mul]
    have h681 : (10 : ℝ) ^ 17 ≤ (53 / 50 : ℝ) ^ 681 := by
      rw [pow_succ (53 / 50 : ℝ) 680]
      exact h680.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    have hdiv : (4 : ℝ) / (53 / 50 : ℝ) ^ 681 ≤ 4 / (10 : ℝ) ^ 17 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h681
    have hinv : (1 - (53 / 50 : ℝ)⁻¹)⁻¹ = 53 / 3 := by norm_num
    rw [hinv]
    calc (4 : ℝ) / (53 / 50 : ℝ) ^ 681 * (53 / 3)
        ≤ (4 / (10 : ℝ) ^ 17) * (53 / 3) := mul_le_mul_of_nonneg_right hdiv (by norm_num)
      _ < (1.223e-13 : ℝ) := by norm_num

end ClaimC25Cauchy

theorem solution :
    ((Summable fun k => |Hcoef 17 (k + 682)|) ∧
        (∑' k, |Hcoef 17 (k + 682)|) < (6.982e-54 : ℝ)) ∧
      ((Summable fun k => |Hcoef 18 (k + 682)|) ∧
        (∑' k, |Hcoef 18 (k + 682)|) < (1.223e-13 : ℝ)) :=
  ⟨ClaimC25Cauchy.tail_17, ClaimC25Cauchy.tail_18⟩
