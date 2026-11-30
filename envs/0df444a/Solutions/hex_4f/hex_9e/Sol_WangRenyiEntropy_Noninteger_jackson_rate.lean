-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.jackson_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:57:21.751556+00:00
-- url     : https://prove2.me/submissions/50911325-4639-4f64-b68e-66874cb4387f

import Mathlib
noncomputable section
open Real intervalIntegral
namespace JackAux
def gf (α θ : ℝ) : ℝ := |Real.cos (θ / 2)| ^ (2 * α)
def Ic (α : ℝ) (n : ℕ) : ℝ := ∫ θ in (0:ℝ)..π, gf α θ * Real.cos (n * θ)
lemma gf_nonneg (α θ : ℝ) : 0 ≤ gf α θ := Real.rpow_nonneg (abs_nonneg _) _
lemma gf_le_one {α : ℝ} (hα : 0 < α) (θ : ℝ) : gf α θ ≤ 1 :=
  Real.rpow_le_one (abs_nonneg _) (abs_cos_le_one _) (by positivity)
lemma gf_cont {α : ℝ} (hα : 0 < α) : Continuous (gf α) := by
  unfold gf
  exact (continuous_abs.comp (Real.continuous_cos.comp (continuous_id.div_const 2))).rpow_const
    (fun _ => Or.inr (by positivity))
lemma abs_Ic_le {α : ℝ} (hα : 0 < α) (n : ℕ) : |Ic α n| ≤ π := by
  unfold Ic
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := 1)
    (f := fun θ => gf α θ * Real.cos (n * θ)) (fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gf_nonneg α x)]
      exact mul_le_one₀ (gf_le_one hα x) (abs_nonneg _) (abs_cos_le_one _))
  rw [Real.norm_eq_abs] at h
  simpa [abs_of_pos Real.pi_pos] using h
lemma cos_half_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 0 ≤ Real.cos (θ / 2) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
lemma recurrence {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (α + n + 1) * Ic α (n + 1) = (α - n) * Ic α n := by
  set p : ℝ := 2 * α + 1 with hp
  set b : ℝ := (2 * n + 1) / 2 with hb
  let h : ℝ → ℝ := fun θ => Real.cos (θ / 2) ^ p * Real.sin (b * θ)
  let h' : ℝ → ℝ := fun θ =>
    p * Real.cos (θ / 2) ^ (p - 1) * (-Real.sin (θ / 2) * (1 / 2)) * Real.sin (b * θ) +
      Real.cos (θ / 2) ^ p * (Real.cos (b * θ) * b)
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) π, HasDerivAt h (h' x) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => Real.cos (θ / 2)) (-Real.sin (x / 2) * (1 / 2)) x := by
      have := (Real.hasDerivAt_cos (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
      exact this.congr_deriv (by simp)
    have h2 := (Real.hasDerivAt_rpow_const (x := Real.cos (x / 2)) (p := p)
      (Or.inr (by rw [hp]; linarith))).comp x h1
    have h3 : HasDerivAt (fun θ : ℝ => Real.sin (b * θ)) (Real.cos (b * x) * b) x := by
      have := (Real.hasDerivAt_sin (b * x)).comp x ((hasDerivAt_id x).const_mul b)
      exact this.congr_deriv (by simp)
    have := h2.mul h3
    exact this
  have hcontd : Continuous h' := by
    have hc1 : Continuous fun θ : ℝ => Real.cos (θ / 2) :=
      Real.continuous_cos.comp (continuous_id.div_const 2)
    simp only [h']
    refine Continuous.add (Continuous.mul (Continuous.mul (Continuous.mul continuous_const
      (hc1.rpow_const (fun _ => Or.inr (by rw [hp]; linarith)))) (by fun_prop)) (by fun_prop))
      (Continuous.mul (hc1.rpow_const (fun _ => Or.inr (by rw [hp]; linarith))) (by fun_prop))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcontd.intervalIntegrable 0 π)
  have hpne : p ≠ 0 := by rw [hp]; linarith
  have hhpi : h π = 0 := by
    simp only [h]
    rw [show π / 2 = π / 2 from rfl, Real.cos_pi_div_two, Real.zero_rpow hpne, zero_mul]
  have hh0 : h 0 = 0 := by simp [h]
  rw [hhpi, hh0, sub_zero] at hFTC
  have hcongr : ∀ x ∈ Set.uIcc (0:ℝ) π, h' x =
      gf α x * Real.cos ((n:ℝ) * x) * ((2 * n + 1) / 4 - (2 * α + 1) / 4) +
      gf α x * Real.cos (((n + 1 : ℕ) : ℝ) * x) * ((2 * n + 1) / 4 + (2 * α + 1) / 4) := by
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    have hc := cos_half_nonneg hx.1 hx.2
    have hg : gf α x = Real.cos (x / 2) ^ (2 * α) := by
      unfold gf; rw [abs_of_nonneg hc]
    have hpm : p - 1 = 2 * α := by rw [hp]; ring
    have hcp : Real.cos (x / 2) ^ p = Real.cos (x / 2) ^ (2 * α) * Real.cos (x / 2) := by
      rw [hp]; exact Real.rpow_add_one' hc (by linarith)
    have e1 : (n:ℝ) * x = b * x - x / 2 := by rw [hb]; ring
    have e2 : (((n + 1 : ℕ) : ℝ)) * x = b * x + x / 2 := by rw [hb]; push_cast; ring
    simp only [h']
    rw [hpm, hcp, hg, e1, e2, Real.cos_sub, Real.cos_add, hp, hb]
    ring
  rw [intervalIntegral.integral_congr hcongr] at hFTC
  have hi1 : IntervalIntegrable (fun x => gf α x * Real.cos ((n:ℝ) * x)) MeasureTheory.volume 0 π :=
    ((gf_cont hα).mul (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => gf α x * Real.cos (((n + 1 : ℕ) : ℝ) * x))
      MeasureTheory.volume 0 π :=
    ((gf_cont hα).mul (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.mul_const _) (hi2.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hFTC
  have : Ic α n * ((2 * n + 1) / 4 - (2 * α + 1) / 4) +
      Ic α (n + 1) * ((2 * n + 1) / 4 + (2 * α + 1) / 4) = 0 := hFTC
  linarith
lemma decay {α : ℝ} (hα : 0 < α) (n : ℕ) :
    |Ic α n| * ((n:ℝ) + α) ^ (2 * α + 1) ≤ π * ((Nat.ceil α : ℝ) + α) ^ (2 * α + 1) := by
  set s : ℝ := 2 * α + 1 with hs
  set N0 : ℕ := Nat.ceil α
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hmono : ∀ m : ℕ, m ≤ N0 → ((m:ℝ) + α) ^ s ≤ ((N0:ℝ) + α) ^ s := fun m hm =>
    Real.rpow_le_rpow (by positivity) (by have : (m:ℝ) ≤ N0 := by exact_mod_cast hm
                                          linarith) hs0
  induction n with
  | zero =>
    have := hmono 0 (Nat.zero_le _)
    have hI := abs_Ic_le hα 0
    calc |Ic α 0| * (((0:ℕ):ℝ) + α) ^ s ≤ π * (((0:ℕ):ℝ) + α) ^ s :=
          mul_le_mul_of_nonneg_right hI (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left this Real.pi_pos.le
  | succ n ih =>
    by_cases hn : n + 1 ≤ N0
    · have := hmono (n + 1) hn
      have hI := abs_Ic_le hα (n + 1)
      calc |Ic α (n + 1)| * (((n + 1 : ℕ):ℝ) + α) ^ s ≤ π * (((n + 1 : ℕ):ℝ) + α) ^ s :=
            mul_le_mul_of_nonneg_right hI (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left this Real.pi_pos.le
    · push Not at hn
      have hαn : α ≤ n := by
        have h1 : α ≤ (N0:ℝ) := Nat.le_ceil α
        have h2 : (N0:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hn
        linarith
      set u : ℝ := (n:ℝ) + α with hu
      have hu0 : 0 < u := by rw [hu]; positivity
      have hrec := recurrence hα n
      have hI : |Ic α (n + 1)| = (n - α) / (α + n + 1) * |Ic α n| := by
        have hpos : 0 < α + n + 1 := by positivity
        have : Ic α (n + 1) = (α - n) / (α + n + 1) * Ic α n := by
          field_simp; linarith
        rw [this, abs_mul, abs_div, abs_of_pos hpos, abs_of_nonpos (by linarith)]
        ring
      have hB : 1 + s * (-1 / (u + 1)) ≤ (1 + (-1 / (u + 1))) ^ s :=
        one_add_mul_self_le_rpow_one_add (by
          rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]; linarith) (by rw [hs]; linarith)
      have hq : 1 + (-1 / (u + 1)) = u / (u + 1) := by field_simp; ring
      rw [hq, Real.div_rpow hu0.le (by linarith)] at hB
      have hpow : 0 < (u + 1) ^ s := by positivity
      have hratio : (n - α) / (α + n + 1) * (u + 1) ^ s ≤ u ^ s := by
        have h1 : (n - α) / (α + n + 1) = 1 + s * (-1 / (u + 1)) := by
          rw [hu, hs]; field_simp; ring
        rw [h1]
        calc (1 + s * (-1 / (u + 1))) * (u + 1) ^ s ≤ u ^ s / (u + 1) ^ s * (u + 1) ^ s :=
              mul_le_mul_of_nonneg_right hB hpow.le
          _ = u ^ s := by field_simp
      have hcast : (((n + 1 : ℕ) : ℝ) + α) = u + 1 := by rw [hu]; push_cast; ring
      rw [hcast, hI]
      calc (n - α) / (α + n + 1) * |Ic α n| * (u + 1) ^ s
          = |Ic α n| * ((n - α) / (α + n + 1) * (u + 1) ^ s) := by ring
        _ ≤ |Ic α n| * u ^ s := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
        _ ≤ _ := ih
end JackAux
open Real intervalIntegral
namespace JackAux
lemma gf_periodic (α : ℝ) : Function.Periodic (gf α) (2 * π) := by
  intro θ; unfold gf
  rw [show (θ + 2 * π) / 2 = θ / 2 + π by ring, Real.cos_add_pi, abs_neg]
lemma gf_even (α θ : ℝ) : gf α (-θ) = gf α θ := by
  unfold gf; rw [neg_div, Real.cos_neg]
instance hfact2pi : Fact (0 < 2 * π) := ⟨by positivity⟩
def gC (α : ℝ) (hα : 0 < α) : C(AddCircle (2 * π), ℂ) where
  toFun x := ((gf_periodic α).lift x : ℂ)
  continuous_toFun := continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (gf_cont hα))
lemma gC_coe {α : ℝ} (hα : 0 < α) (θ : ℝ) : gC α hα (θ : AddCircle (2 * π)) = (gf α θ : ℂ) := by
  show ((gf_periodic α).lift (θ : AddCircle (2 * π)) : ℂ) = _
  rw [Function.Periodic.lift_coe]
lemma fourier_coe_2pi (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * π)) = Complex.exp ((n : ℂ) * x * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
lemma integral_symm (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x in (-π)..π, f x = ∫ x in (0:ℝ)..π, (f x + f (-x)) := by
  have h1 : ∫ x in (0:ℝ)..π, (f x + f (-x)) = (∫ x in (0:ℝ)..π, f x) + ∫ x in (0:ℝ)..π, f (-x) :=
    intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      ((hf.comp continuous_neg).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), h1]
  have : ∫ x in (0:ℝ)..π, f (-x) = ∫ x in (-π)..0, f x := by
    rw [intervalIntegral.integral_comp_neg]; simp
  rw [this]; ring
lemma cos_natAbs (n : ℤ) (x : ℝ) : Real.cos ((n.natAbs : ℝ) * x) = Real.cos ((n : ℝ) * x) := by
  have : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this]
  rcases abs_cases (n : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, neg_mul, Real.cos_neg]
lemma coeff_eq {α : ℝ} (hα : 0 < α) (n : ℤ) :
    fourierCoeff (gC α hα) n = ((Ic α n.natAbs / π : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n (-π)]
  rw [show -π + 2 * π = π by ring]
  have hpt : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * π)) • gC α hα (x : AddCircle (2 * π)) =
      ((gf α x * Real.cos (n * x) : ℝ) : ℂ) - ((gf α x * Real.sin (n * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [fourier_coe_2pi, gC_coe, smul_eq_mul]
    have : ((-n : ℤ) : ℂ) * x * Complex.I = ((-(n * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp_rw [hpt]
  have hc : Continuous fun x : ℝ => gf α x * Real.cos (n * x) := (gf_cont hα).mul (by fun_prop)
  have hs : Continuous fun x : ℝ => gf α x * Real.sin (n * x) := (gf_cont hα).mul (by fun_prop)
  rw [intervalIntegral.integral_sub (f := fun x => ((gf α x * Real.cos (n * x) : ℝ) : ℂ))
    (g := fun x => ((gf α x * Real.sin (n * x) : ℝ) : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _)
    (((Complex.continuous_ofReal.comp hs).mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_symm _ hc, integral_symm _ hs]
  have h1 : ∫ x in (0:ℝ)..π, (gf α x * Real.cos (n * x) + gf α (-x) * Real.cos (n * -x)) =
      2 * Ic α n.natAbs := by
    unfold Ic
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x
    rw [gf_even, mul_neg, Real.cos_neg, cos_natAbs]; ring
  have h2 : ∫ x in (0:ℝ)..π, (gf α x * Real.sin (n * x) + gf α (-x) * Real.sin (n * -x)) = 0 := by
    have : ∀ x : ℝ, gf α x * Real.sin (n * x) + gf α (-x) * Real.sin (n * -x) = 0 := by
      intro x; rw [gf_even, mul_neg, Real.sin_neg]; ring
    simp only [this, intervalIntegral.integral_zero]
  rw [h1, h2, Complex.real_smul]
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring
lemma Ic_le {α : ℝ} (hα : 0 < α) (m : ℕ) :
    |Ic α m| ≤ π * ((Nat.ceil α : ℝ) + α) ^ (2 * α + 1) * ((m : ℝ) + α) ^ (-(2 * α + 1)) := by
  have h := decay hα m
  have hp : 0 < ((m : ℝ) + α) ^ (2 * α + 1) := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hp]
  exact h
lemma summable_shift {α : ℝ} (hα : 0 < α) :
    Summable (fun m : ℕ => ((m : ℝ) + α) ^ (-(2 * α + 1))) := by
  rw [← summable_nat_add_iff 1]
  have hs : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ)) ^ (-(2 * α + 1))) := by
    rw [summable_nat_add_iff 1 (f := fun m : ℕ => ((m : ℝ)) ^ (-(2 * α + 1)))]
    exact Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hs
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
lemma coeff_summable {α : ℝ} (hα : 0 < α) : Summable (fourierCoeff (gC α hα)) := by
  set K := π * ((Nat.ceil α : ℝ) + α) ^ (2 * α + 1)
  have hb : ∀ n : ℤ, ‖fourierCoeff (gC α hα) n‖ ≤
      K / π * ((n.natAbs : ℝ) + α) ^ (-(2 * α + 1)) := by
    intro n
    rw [coeff_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos,
      div_le_iff₀ Real.pi_pos]
    have := Ic_le hα n.natAbs
    calc |Ic α n.natAbs| ≤ K * ((n.natAbs : ℝ) + α) ^ (-(2 * α + 1)) := this
      _ = _ := by field_simp
  refine Summable.of_norm_bounded (g := fun n : ℤ => K / π * ((n.natAbs : ℝ) + α) ^ (-(2 * α + 1)))
    ?_ hb
  apply Summable.of_nat_of_neg
  · simpa using (summable_shift hα).mul_left (K / π)
  · simpa using (summable_shift hα).mul_left (K / π)
lemma cos_series {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    HasSum (fun m : ℕ => 2 * Ic α m * Real.cos (m * θ) / π) (gf α θ + Ic α 0 / π) := by
  have h := (has_pointwise_sum_fourier_series_of_summable (coeff_summable hα)
    (θ : AddCircle (2 * π))).nat_add_neg
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · funext m
    rw [smul_eq_mul, smul_eq_mul, coeff_eq, coeff_eq, fourier_coe_2pi, fourier_coe_2pi]
    have e1 : ((m : ℤ).natAbs) = m := Int.natAbs_natCast m
    have e2 : ((-(m : ℤ)).natAbs) = m := by simp
    rw [e1, e2]
    have : Complex.exp ((((m : ℤ) : ℂ)) * θ * Complex.I) +
        Complex.exp ((((-(m : ℤ)) : ℤ) : ℂ) * θ * Complex.I) = 2 * Complex.cos (m * θ) := by
      rw [Complex.two_cos]; push_cast; ring_nf
    push_cast
    rw [← mul_add]
    push_cast at this
    rw [this]
    push_cast; ring
  · rw [gC_coe, coeff_eq, fourier_coe_2pi]
    simp
end JackAux
open Real Polynomial
namespace JackAux
lemma tele {s m : ℝ} (hs : 1 < s) (hm : 2 ≤ m) :
    (s - 1) * m ^ (-s) ≤ (m - 1) ^ (1 - s) - m ^ (1 - s) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hq : 0 < (m - 1) / m := div_pos hm1 hm0
  have hsplit : (m - 1) ^ (1 - s) = ((m - 1) / m) ^ (1 - s) * m ^ (1 - s) := by
    rw [← Real.mul_rpow hq.le hm0.le]; congr 1; field_simp
  have hlog : Real.log ((m - 1) / m) ≤ -(1 / m) := by
    have := Real.log_le_sub_one_of_pos hq
    have e : (m - 1) / m - 1 = -(1 / m) := by field_simp; ring
    linarith
  have hexp : 1 + (s - 1) / m ≤ ((m - 1) / m) ^ (1 - s) := by
    rw [Real.rpow_def_of_pos hq]
    have h1 := Real.add_one_le_exp (Real.log ((m - 1) / m) * (1 - s))
    have h2 : (s - 1) / m ≤ Real.log ((m - 1) / m) * (1 - s) := by
      have : Real.log ((m - 1) / m) * (1 - s) ≥ (-(1 / m)) * (1 - s) :=
        mul_le_mul_of_nonpos_right hlog (by linarith)
      have e : (-(1 / m)) * (1 - s) = (s - 1) / m := by ring
      linarith
    linarith
  have hpow : m ^ (1 - s) = m ^ (-s) * m := by
    rw [show 1 - s = -s + 1 by ring, Real.rpow_add_one hm0.ne']
  rw [hsplit]
  have hp : 0 ≤ m ^ (1 - s) := by positivity
  have : (1 + (s - 1) / m) * m ^ (1 - s) ≤ ((m - 1) / m) ^ (1 - s) * m ^ (1 - s) :=
    mul_le_mul_of_nonneg_right hexp hp
  have e : (1 + (s - 1) / m) * m ^ (1 - s) = m ^ (1 - s) + (s - 1) * m ^ (-s) := by
    rw [hpow]; field_simp
  linarith
lemma tail_sum {s : ℝ} (hs : 1 < s) (k : ℕ) (hk : 1 ≤ k) :
    ∑' i : ℕ, (((i + k + 1 : ℕ) : ℝ)) ^ (-s) ≤ (k : ℝ) ^ (1 - s) / (s - 1) := by
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro N
  have hs1 : 0 < s - 1 := by linarith
  rw [le_div_iff₀ hs1, Finset.sum_mul]
  have hstep : ∀ i ∈ Finset.range N, (((i + k + 1 : ℕ) : ℝ)) ^ (-s) * (s - 1) ≤
      (((i + k : ℕ) : ℝ)) ^ (1 - s) - (((i + 1 + k : ℕ) : ℝ)) ^ (1 - s) := by
    intro i _
    have hm : (2 : ℝ) ≤ ((i + k + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have := tele hs hm
    have e1 : (((i + k + 1 : ℕ) : ℝ)) - 1 = ((i + k : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((i + 1 + k : ℕ) : ℝ) = ((i + k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at this; rw [e2]; linarith
  calc ∑ i ∈ Finset.range N, (((i + k + 1 : ℕ) : ℝ)) ^ (-s) * (s - 1)
      ≤ ∑ i ∈ Finset.range N, ((((i + k : ℕ) : ℝ)) ^ (1 - s) - (((i + 1 + k : ℕ) : ℝ)) ^ (1 - s)) :=
        Finset.sum_le_sum hstep
    _ = (((0 + k : ℕ) : ℝ)) ^ (1 - s) - (((N + k : ℕ) : ℝ)) ^ (1 - s) :=
        Finset.sum_range_sub' (fun i => (((i + k : ℕ) : ℝ)) ^ (1 - s)) N
    _ ≤ (k : ℝ) ^ (1 - s) := by
        have : 0 ≤ (((N + k : ℕ) : ℝ)) ^ (1 - s) := by positivity
        simp only [zero_add]; linarith
def Pk (α : ℝ) (k : ℕ) : ℝ[X] :=
  C (-(Ic α 0 / π)) + ∑ m ∈ Finset.range (k + 1),
    C (2 * Ic α m / π) * (Chebyshev.T ℝ (m : ℤ)).comp (2 * X - 1)
lemma Pk_natDegree (α : ℝ) (k : ℕ) : (Pk α k).natDegree ≤ k := by
  unfold Pk
  apply (natDegree_add_le _ _).trans
  apply max_le (by simp)
  apply natDegree_sum_le_of_forall_le
  intro m hm
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_comp_le).trans
  have h1 : (Chebyshev.T ℝ (m : ℤ)).natDegree = m := by
    rw [Chebyshev.natDegree_T]; simp
  have h2 : (2 * X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  rw [h1]
  have := Finset.mem_range.mp hm
  calc m * (2 * X - 1 : ℝ[X]).natDegree ≤ m * 1 := Nat.mul_le_mul_left _ h2
    _ ≤ k := by omega
end JackAux
open JackAux in
theorem jack_final (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - Real.rpow x α| ≤ C * Real.rpow k (-2 * α) := by
  set s : ℝ := 2 * α + 1 with hs
  set K : ℝ := π * ((Nat.ceil α : ℝ) + α) ^ s with hK
  have hKpos : 0 < K := by positivity
  have hs1 : 1 < s := by rw [hs]; linarith
  refine ⟨2 * K / π / (s - 1), by
    have : 0 < s - 1 := by linarith
    positivity, fun k hk => ⟨Pk α k, Pk_natDegree α k, fun x hx => ?_⟩⟩
  set θ := Real.arccos (2 * x - 1) with hθ
  have hcos : Real.cos θ = 2 * x - 1 := Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
  have hxα : Real.rpow x α = gf α θ := by
    unfold gf
    have hsq : Real.cos (θ / 2) ^ 2 = x := by rw [Real.cos_sq, show 2 * (θ / 2) = θ by ring, hcos]; ring
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs, hsq]; rfl
  have heval : (Pk α k).eval x = -(Ic α 0 / π) +
      ∑ m ∈ Finset.range (k + 1), 2 * Ic α m * Real.cos (m * θ) / π := by
    unfold Pk
    rw [eval_add, eval_C, eval_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [eval_mul, eval_C, eval_comp]
    have : eval x (2 * X - 1 : ℝ[X]) = Real.cos θ := by rw [hcos]; simp
    rw [this, Chebyshev.T_real_cos]
    push_cast; ring
  set f : ℕ → ℝ := fun m => 2 * Ic α m * Real.cos (m * θ) / π with hf
  have hsum := cos_series hα θ
  have htot := hsum.summable.sum_add_tsum_nat_add (k + 1)
  rw [hsum.tsum_eq] at htot
  have hbd : ∀ i : ℕ, ‖f (i + (k + 1))‖ ≤ 2 * K / π * (((i + k + 1 : ℕ) : ℝ)) ^ (-s) := by
    intro i
    rw [Real.norm_eq_abs, hf]
    simp only
    have hI := Ic_le hα (i + (k + 1))
    have hm : (0 : ℝ) < ((i + k + 1 : ℕ) : ℝ) := by positivity
    have hmono : ((((i + (k + 1) : ℕ) : ℝ)) + α) ^ (-s) ≤ (((i + k + 1 : ℕ) : ℝ)) ^ (-s) := by
      apply Real.rpow_le_rpow_of_nonpos hm (by push_cast; linarith) (by linarith)
    rw [abs_div, abs_of_pos Real.pi_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hc := Real.abs_cos_le_one ((((i + (k + 1)) : ℕ) : ℝ) * θ)
    rw [div_le_iff₀ Real.pi_pos]
    have h1 : |Ic α (i + (k + 1))| ≤ K * (((i + k + 1 : ℕ) : ℝ)) ^ (-s) :=
      hI.trans (mul_le_mul_of_nonneg_left hmono hKpos.le)
    have h2 : 2 * |Ic α (i + (k + 1))| * |Real.cos ((((i + (k + 1)) : ℕ) : ℝ) * θ)| ≤
        2 * |Ic α (i + (k + 1))| := by
      have := abs_nonneg (Ic α (i + (k + 1)))
      nlinarith [abs_nonneg (Real.cos ((((i + (k + 1)) : ℕ) : ℝ) * θ))]
    have e : 2 * K / π * (((i + k + 1 : ℕ) : ℝ)) ^ (-s) * π = 2 * (K * (((i + k + 1 : ℕ) : ℝ)) ^ (-s)) := by
      field_simp
    rw [e]; linarith
  have hgs : Summable (fun i : ℕ => 2 * K / π * (((i + k + 1 : ℕ) : ℝ)) ^ (-s)) := by
    apply Summable.mul_left
    have := (summable_nat_add_iff (k + 1) (f := fun m : ℕ => ((m : ℝ)) ^ (-s))).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
    simpa [add_assoc] using this
  have htail := tsum_of_norm_bounded hgs.hasSum hbd
  rw [tsum_mul_left] at htail
  have hts := tail_sum hs1 k hk
  rw [heval, hxα, Real.norm_eq_abs] at *
  have key : -(Ic α 0 / π) + ∑ m ∈ Finset.range (k + 1), f m - gf α θ =
      -(∑' i, f (i + (k + 1))) := by linarith
  rw [show ∑ m ∈ Finset.range (k + 1), 2 * Ic α m * Real.cos (m * θ) / π =
    ∑ m ∈ Finset.range (k + 1), f m from rfl, key, abs_neg]
  have hexp : (k : ℝ) ^ (1 - s) = Real.rpow k (-2 * α) := by
    rw [hs, show (1 - (2 * α + 1)) = -2 * α by ring]; rfl
  calc |∑' i, f (i + (k + 1))| ≤ 2 * K / π * ∑' i : ℕ, (((i + k + 1 : ℕ) : ℝ)) ^ (-s) := htail
    _ ≤ 2 * K / π * ((k : ℝ) ^ (1 - s) / (s - 1)) :=
        mul_le_mul_of_nonneg_left hts (by positivity)
    _ = 2 * K / π / (s - 1) * Real.rpow k (-2 * α) := by rw [← hexp]; ring
end
theorem solution (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - Real.rpow x α| ≤ C * Real.rpow k (-2 * α) :=
  jack_final α hα
