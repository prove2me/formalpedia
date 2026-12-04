-- Prove2me | solution 1 for LRTempElim.sech_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:42:59.861021+00:00
-- url     : https://prove2.me/submissions/8d4f89ba-b717-4a59-997b-2bb5689b430a

import Mathlib

namespace LRTempElimAux

open MeasureTheory Set

theorem bern3 :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 3)).eval (1 / 4 : ℝ) = 3 / 64 := by
  have h3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  simp [Polynomial.bernoulli, Finset.sum_range_succ, h3, Nat.choose]
  norm_num

/-- `∑ (-1)^m / (2m+1)^3 = π^3 / 32`. -/
theorem beta3 : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((2 * m + 1 : ℝ)) ^ 3) (Real.pi ^ 3 / 32) := by
  have h := hasSum_one_div_nat_pow_mul_sin (k := 1) one_ne_zero (x := 1 / 4)
    ⟨by norm_num, by norm_num⟩
  have e : (2 * 1 + 1 : ℕ) = 3 := rfl
  rw [e, bern3] at h
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b hab => by
    simp only at hab; omega
  have hzero : ∀ n, n ∉ Set.range (fun m : ℕ => 2 * m + 1) →
      1 / (n : ℝ) ^ 3 * Real.sin (2 * Real.pi * n * (1 / 4)) = 0 := by
    intro n hn
    have hev : Even n := by
      rcases Nat.even_or_odd n with h | h
      · exact h
      · exfalso
        obtain ⟨m, hm⟩ := h
        exact hn ⟨m, hm.symm⟩
    obtain ⟨j, rfl⟩ := hev
    have : 2 * Real.pi * ((j + j : ℕ) : ℝ) * (1 / 4) = j * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi, mul_zero]
  have h2 := (hinj.hasSum_iff hzero).mpr h
  have hval : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 3 / 2 / (Nat.factorial 3 : ℝ) * (3 / 64) =
      Real.pi ^ 3 / 32 := by
    norm_num [Nat.factorial]
    ring
  rw [hval] at h2
  convert h2 using 1
  funext m
  simp only [Function.comp]
  have harg : 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * (1 / 4) = m * Real.pi + Real.pi / 2 := by
    push_cast; ring
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  push_cast
  ring

theorem gamma_int (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(a * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(a * t)) = 2 / a ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := a) (by norm_num) ha
  have hG : Real.Gamma 3 = 2 := by
    have h2 := Real.Gamma_nat_eq_factorial 2
    have e3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [e3] at h2
    rw [h2]
    norm_num [Nat.factorial]
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * Real.exp (-(a * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(a * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have : ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [this, Real.rpow_natCast]
  have hval : ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(a * t)) = 2 / a ^ 3 := by
    rw [← hcongr, h, hG]
    have : (1 / a) ^ (3 : ℝ) = (1 / a) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [this]
    field_simp
  refine ⟨?_, hval⟩
  by_contra hni
  have h0 : ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(a * t)) = 0 := integral_undef hni
  rw [h0] at hval
  have : (2 : ℝ) / a ^ 3 ≠ 0 := by positivity
  exact this hval.symm

/-- Terms of the expansion of `u² sech u` on `(0, ∞)`. -/
noncomputable def F (n : ℕ) (u : ℝ) : ℝ :=
  (-1) ^ n * (2 * (u ^ 2 * Real.exp (-((2 * n + 1 : ℝ) * u))))

theorem F_sum (u : ℝ) (hu : 0 < u) : HasSum (fun n => F n u) (u ^ 2 * (Real.cosh u)⁻¹) := by
  have hr : |(-Real.exp (-(2 * u)))| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(2 * u)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left (2 * u ^ 2 * Real.exp (-u))
  have hE : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hval : 2 * u ^ 2 * Real.exp (-u) * (1 - -Real.exp (-(2 * u)))⁻¹ =
      u ^ 2 * (Real.cosh u)⁻¹ := by
    have h2 : Real.exp (-(2 * u)) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, h2, Real.exp_neg, sub_neg_eq_add]
    have key : ∀ E : ℝ, 0 < E →
        2 * u ^ 2 * E⁻¹ * (1 + E⁻¹ * E⁻¹)⁻¹ = u ^ 2 * ((E + E⁻¹) / 2)⁻¹ := by
      intro E hEpos
      have hEne : E ≠ 0 := hEpos.ne'
      have e1 : 1 + E⁻¹ * E⁻¹ = (E ^ 2 + 1) / E ^ 2 := by field_simp
      have e2 : (E + E⁻¹) / 2 = (E ^ 2 + 1) / (2 * E) := by field_simp
      have h7 : E ^ 2 + 1 ≠ 0 := by positivity
      rw [e1, e2, inv_div, inv_div]
      field_simp
    exact key _ (Real.exp_pos u)
  rw [hval] at hg
  have hfun : (fun n => F n u) =
      fun n : ℕ => 2 * u ^ 2 * Real.exp (-u) * (-Real.exp (-(2 * u))) ^ n := by
    funext n
    simp only [F]
    have h1 : Real.exp (-((2 * n + 1 : ℝ) * u)) = Real.exp (-u) * Real.exp (-(2 * u)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [h1, neg_pow]
    ring
  rw [hfun]
  exact hg

theorem F_int (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) ∧
    ∫ u in Ioi (0 : ℝ), F n u = (-1) ^ n * (4 / (2 * n + 1 : ℝ) ^ 3) ∧
    ∫ u in Ioi (0 : ℝ), ‖F n u‖ = 4 / (2 * n + 1 : ℝ) ^ 3 := by
  have ha : (0 : ℝ) < 2 * n + 1 := by positivity
  obtain ⟨hi, hv⟩ := gamma_int (2 * n + 1) ha
  have hi' : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-((2 * n + 1 : ℝ) * u)))
      (volume.restrict (Ioi 0)) := hi
  refine ⟨(hi'.const_mul 2).const_mul _, ?_, ?_⟩
  · simp only [F]
    rw [integral_const_mul, integral_const_mul, hv]
    ring
  · have hn : ∀ u : ℝ, ‖F n u‖ = 2 * (u ^ 2 * Real.exp (-((2 * n + 1 : ℝ) * u))) := by
      intro u
      simp only [F]
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    simp_rw [hn]
    rw [integral_const_mul, hv]
    ring

theorem half : ∫ u in Ioi (0 : ℝ), u ^ 2 * (Real.cosh u)⁻¹ = Real.pi ^ 3 / 8 := by
  have hsumm : Summable fun n : ℕ => ∫ u in Ioi (0 : ℝ), ‖F n u‖ := by
    have h1 : Summable fun n : ℕ => (4 : ℝ) / (2 * n + 1 : ℝ) ^ 3 := by
      have h := (beta3.summable.abs)
      refine (h.mul_left 4).congr fun n => ?_
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
      ring
    exact h1.congr fun n => ((F_int n).2.2).symm
  have hs := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (fun n => (F_int n).1) hsumm
  have hpt : ∫ u in Ioi (0 : ℝ), ∑' n, F n u = ∫ u in Ioi (0 : ℝ), u ^ 2 * (Real.cosh u)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => (F_sum u hu).tsum_eq
  rw [hpt] at hs
  have hb : HasSum (fun n : ℕ => ∫ u in Ioi (0 : ℝ), F n u) (4 * (Real.pi ^ 3 / 32)) := by
    have hfun : (fun n : ℕ => ∫ u in Ioi (0 : ℝ), F n u) =
        fun n : ℕ => 4 * ((-1 : ℝ) ^ n / ((2 * n + 1 : ℝ)) ^ 3) := by
      funext n
      rw [(F_int n).2.1]
      ring
    rw [hfun]
    exact beta3.mul_left 4
  rw [hs.unique hb]
  ring

end LRTempElimAux

theorem solution :
    ∫ u : ℝ, u ^ 2 * (Real.cosh u)⁻¹ = Real.pi ^ 3 / 4 := by
  have h := integral_comp_abs (f := fun v : ℝ => v ^ 2 * (Real.cosh v)⁻¹)
  have e : (fun x : ℝ => (fun v : ℝ => v ^ 2 * (Real.cosh v)⁻¹) |x|) =
      fun u : ℝ => u ^ 2 * (Real.cosh u)⁻¹ := by
    funext x
    simp only [sq_abs, Real.cosh_abs]
  rw [e, LRTempElimAux.half] at h
  rw [h]
  ring
