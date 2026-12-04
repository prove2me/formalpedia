-- Prove2me | solution 1 for LL_PintzG1201.leaf_zero_to_right
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T16:05:23.614391+00:00
-- url     : https://prove2.me/submissions/f82915d8-eb71-4bce-8b61-5c707eb1d11c

import Definitions.hex_62.hex_65.Def_LL_PintzG1201_gP
import Definitions.hex_1d.hex_57.Def_LL_PintzG1201_Gc
import Definitions.hex_0e.hex_43.Def_LL_PintzG1201_GR

open LL_PintzG1201

namespace PintzLeafAux

noncomputable section

/-! ### 1. Basic properties of `gP`, `GR`, and `(Gc (a + t * I)).re` -/

lemma gP_expanded (u : ℝ) :
    gP u = (32 - 40 * u ^ 2 + 20 * u ^ 3 - u ^ 5) / 30 := by
  unfold gP; ring

lemma gP_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : 0 ≤ gP u := by
  unfold gP
  have h1 : 0 ≤ (2 - u) ^ 3 := pow_nonneg (by linarith) 3
  have h2 : 0 ≤ 4 + 6 * u + u ^ 2 := by nlinarith only [hu0]
  positivity

lemma gP_le_m {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : gP u ≤ 16 / 15 := by
  rw [gP_expanded]
  have h : 0 ≤ u ^ 2 * ((2 - u) * 20 + u ^ 3) := by
    have h1 : 0 ≤ 2 - u := by linarith
    positivity
  linarith

lemma gP_ge_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 11 / 30 ≤ gP u := by
  rw [gP_expanded]
  have h : 0 ≤ (1 - u) * (21 + 21 * u - 19 * u ^ 2 + u ^ 3 + u ^ 4) := by
    have h1 : 0 ≤ 1 - u := by linarith
    have hu2 : u ^ 2 ≤ u := by nlinarith only [hu0, hu1]
    have h3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have h4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
    have h2 : 0 ≤ 21 + 21 * u - 19 * u ^ 2 + u ^ 3 + u ^ 4 := by linarith
    exact mul_nonneg h1 h2
  linarith

def gP1 (u : ℝ) : ℝ := (-80 * u + 60 * u ^ 2 - 5 * u ^ 4) / 30
def gP2 (u : ℝ) : ℝ := (-80 + 120 * u - 20 * u ^ 3) / 30
def gP3 (u : ℝ) : ℝ := (120 - 60 * u ^ 2) / 30
def gP4 (u : ℝ) : ℝ := -4 * u
def gP5 (_ : ℝ) : ℝ := -4

lemma hasDerivAt_gP (u : ℝ) : HasDerivAt gP (gP1 u) u := by
  have heq : gP = fun x => (32 - 40 * x ^ 2 + 20 * x ^ 3 - x ^ 5) / 30 :=
    funext gP_expanded
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ => (32 - 40 * x ^ 2 + 20 * x ^ 3 - x ^ 5) / 30)
      ((0 - 40 * (2 * u ^ 1) + 20 * (3 * u ^ 2) - 5 * u ^ 4) / 30) u := by
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u ^ 1) u := by
      simpa using hasDerivAt_pow 2 u
    have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    have hp5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by
      simpa using hasDerivAt_pow 5 u
    exact ((((hasDerivAt_const u (32 : ℝ)).fun_sub (hp2.const_mul 40)).fun_add
      (hp3.const_mul 20)).fun_sub hp5).div_const 30
  exact h1.congr_deriv (by unfold gP1; ring)

lemma hasDerivAt_gP1 (u : ℝ) : HasDerivAt gP1 (gP2 u) u := by
  unfold gP1
  have h1 : HasDerivAt (fun x : ℝ => (-80 * x + 60 * x ^ 2 - 5 * x ^ 4) / 30)
      ((-80 * 1 + 60 * (2 * u ^ 1) - 5 * (4 * u ^ 3)) / 30) u := by
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u ^ 1) u := by
      simpa using hasDerivAt_pow 2 u
    have hp4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by
      simpa using hasDerivAt_pow 4 u
    exact ((((hasDerivAt_id u).const_mul (-80)).fun_add (hp2.const_mul 60)).fun_sub
      (hp4.const_mul 5)).div_const 30
  exact h1.congr_deriv (by unfold gP2; ring)

lemma hasDerivAt_gP2 (u : ℝ) : HasDerivAt gP2 (gP3 u) u := by
  unfold gP2
  have h1 : HasDerivAt (fun x : ℝ => (-80 + 120 * x - 20 * x ^ 3) / 30)
      ((0 + 120 * 1 - 20 * (3 * u ^ 2)) / 30) u := by
    have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    exact (((hasDerivAt_const u (-80 : ℝ)).fun_add ((hasDerivAt_id u).const_mul 120)).fun_sub
      (hp3.const_mul 20)).div_const 30
  exact h1.congr_deriv (by unfold gP3; ring)

lemma hasDerivAt_gP3 (u : ℝ) : HasDerivAt gP3 (gP4 u) u := by
  unfold gP3
  have h1 : HasDerivAt (fun x : ℝ => (120 - 60 * x ^ 2) / 30)
      ((0 - 60 * (2 * u ^ 1)) / 30) u := by
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u ^ 1) u := by
      simpa using hasDerivAt_pow 2 u
    exact ((hasDerivAt_const u (120 : ℝ)).fun_sub (hp2.const_mul 60)).div_const 30
  exact h1.congr_deriv (by unfold gP4; ring)

lemma hasDerivAt_gP4 (u : ℝ) : HasDerivAt gP4 (gP5 u) u := by
  unfold gP4 gP5
  simpa using (hasDerivAt_id u).const_mul (-4 : ℝ)

lemma gP1_nonpos {u : ℝ} (hu0 : 0 ≤ u) : gP1 u ≤ 0 := by
  unfold gP1
  have h : -80 * u + 60 * u ^ 2 - 5 * u ^ 4 = -5 * u * (2 - u) ^ 2 * (4 + u) := by ring
  rw [h]
  have h1 : 0 ≤ (2 - u) ^ 2 := sq_nonneg (2 - u)
  have h2 : 0 ≤ 4 + u := by linarith
  have h3 : 0 ≤ 5 * u * (2 - u) ^ 2 * (4 + u) := by positivity
  linarith

lemma continuous_gP : Continuous gP := by
  have heq : gP = fun x => (32 - 40 * x ^ 2 + 20 * x ^ 3 - x ^ 5) / 30 :=
    funext gP_expanded
  rw [heq]; fun_prop

lemma GR_zero : GR 0 = 8 / 9 := by
  unfold GR
  have hsim : (fun u : ℝ => Real.exp (-(0 : ℝ) * u) * gP u) = gP := by
    ext u; simp
  rw [hsim]
  let F : ℝ → ℝ := fun u => (32 * u - 40 / 3 * u ^ 3 + 5 * u ^ 4 - u ^ 6 / 6) / 30
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt F (gP u) u := by
    intro u _
    have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    have hp4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by
      simpa using hasDerivAt_pow 4 u
    have hp6 : HasDerivAt (fun x : ℝ => x ^ 6) (6 * u ^ 5) u := by
      simpa using hasDerivAt_pow 6 u
    have h1 : HasDerivAt F
        ((32 * 1 - 40 / 3 * (3 * u ^ 2) + 5 * (4 * u ^ 3) - 6 * u ^ 5 / 6) / 30) u :=
      (((((hasDerivAt_id u).const_mul (32 : ℝ)).fun_sub
        (hp3.const_mul (40 / 3 : ℝ))).fun_add (hp4.const_mul (5 : ℝ))).fun_sub
        (hp6.div_const (6 : ℝ))).div_const (30 : ℝ)
    exact h1.congr_deriv (by rw [gP_expanded]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (continuous_gP.intervalIntegrable _ _)]
  norm_num [F]

lemma GR_pos (a : ℝ) : 0 < GR a := by
  unfold GR
  have hcont : ContinuousOn (fun u : ℝ => Real.exp (-a * u) * gP u) (Set.Icc 0 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_gP).continuousOn
  have hnn : ∀ u ∈ Set.Ioc (0 : ℝ) 2, 0 ≤ Real.exp (-a * u) * gP u := fun u hu =>
    mul_nonneg (Real.exp_pos _).le (gP_nonneg hu.1.le hu.2)
  have hpos0 : 0 < Real.exp (-a * 0) * gP 0 := by
    unfold gP; norm_num
  exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 2) hcont hnn
    ⟨0, Set.left_mem_Icc.mpr (by norm_num), hpos0⟩

lemma Gc_re_eq (a t : ℝ) :
    (Gc ((a : ℂ) + (t : ℂ) * Complex.I)).re =
      ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.cos (t * u) * gP u := by
  unfold Gc
  have hcont : Continuous (fun u : ℝ =>
      Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) * (gP u : ℂ)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp continuous_gP)
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 2)
  change Complex.reCLM (∫ u in (0 : ℝ)..2,
    Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) * (gP u : ℂ)) = _
  rw [← hcomm]
  congr 1
  ext u
  change (Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) * (gP u : ℂ)).re = _
  have harg : -((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ) =
      ((-a * u : ℝ) : ℂ) + ((-t * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [Complex.exp_re]
  simp [Real.cos_neg]

/-! ### 2. Monotonicity helpers, integral nonpositivity, and Jordan's inequality -/

lemma integral_nonpos_of_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ u ∈ Set.Icc a b, f u ≤ 0) : ∫ u in a..b, f u ≤ 0 := by
  have hnn : 0 ≤ ∫ u in a..b, -f u :=
    intervalIntegral.integral_nonneg hab fun u hu => neg_nonneg.mpr (hf u hu)
  rw [intervalIntegral.integral_neg] at hnn
  linarith

lemma monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x).deriv]; exact hnn x (interior_subset hx))

lemma antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Icc a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x).deriv]; exact hnp x (interior_subset hx))

lemma jordan_sin {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    (2 / Real.pi) * θ ≤ Real.sin θ := by
  have hpi_gt2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have h2pi_nonneg : 0 ≤ 2 / Real.pi := by positivity
  have h2pi_le1 : 2 / Real.pi ≤ 1 := (div_le_one (by positivity)).mpr hpi_gt2.le
  let θ0 : ℝ := Real.arccos (2 / Real.pi)
  have hθ0_nonneg : 0 ≤ θ0 := Real.arccos_nonneg _
  have hθ0_le : θ0 ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr h2pi_nonneg
  have hcos_θ0 : Real.cos θ0 = 2 / Real.pi :=
    Real.cos_arccos (by linarith) h2pi_le1
  let h : ℝ → ℝ := fun x => Real.sin x - (2 / Real.pi) * x
  have hh : ∀ x, HasDerivAt h (Real.cos x - 2 / Real.pi) x := fun x =>
    ((Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id x).const_mul (2 / Real.pi))).congr_deriv
      (by ring)
  have h0_eq : h 0 = 0 := by simp [h]
  have hpi_eq : h (Real.pi / 2) = 0 := by
    simp only [h, Real.sin_pi_div_two]
    field_simp
    ring
  by_cases hle : θ ≤ θ0
  · have hmono : MonotoneOn h (Set.Icc 0 θ0) :=
      monotoneOn_Icc_of_hasDerivAt hh (fun x hx => by
        have hcx : Real.cos θ0 ≤ Real.cos x :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨hx.1, by linarith [hx.2, hθ0_le, Real.pi_pos]⟩
            ⟨hθ0_nonneg, by linarith [hθ0_le, Real.pi_pos]⟩ hx.2
        linarith [hcos_θ0])
    have := hmono ⟨le_rfl, hθ0_nonneg⟩ ⟨h0, hle⟩ h0
    linarith [h0_eq]
  · push Not at hle
    have hanti : AntitoneOn h (Set.Icc θ0 (Real.pi / 2)) :=
      antitoneOn_Icc_of_hasDerivAt hh (fun x hx => by
        have hcx : Real.cos x ≤ Real.cos θ0 :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨hθ0_nonneg, by linarith [hθ0_le, Real.pi_pos]⟩
            ⟨by linarith [hθ0_nonneg, hx.1], by linarith [hx.2, Real.pi_pos]⟩ hx.1
        linarith [hcos_θ0])
    have := hanti ⟨hle.le, hpi⟩ ⟨hθ0_le, le_rfl⟩ hpi
    linarith [hpi_eq]

/-! ### 3. Double integration by parts & closed forms for `c0`, `B`, `A_t` -/

def c0 (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..2, Real.cos (t * u) * gP u
def fFun (t u : ℝ) : ℝ := ((8 / 9 : ℝ) * Real.cos (t * u) - c0 t) * gP u
def H1 (t x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, fFun t u
def H2 (t x : ℝ) : ℝ := ∫ v in (0 : ℝ)..x, H1 t v
def At (t x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, (x - u) * Real.cos (t * u) * gP u
def Bfun (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, (x - u) * gP u

lemma continuous_fFun (t : ℝ) : Continuous (fFun t) := by
  unfold fFun
  exact ((continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul continuous_id))).sub continuous_const).mul continuous_gP

lemma hasDerivAt_H1 (t x : ℝ) : HasDerivAt (H1 t) (fFun t x) x :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_fFun t).intervalIntegrable _ _)
    ((continuous_fFun t).stronglyMeasurableAtFilter _ _) (continuous_fFun t).continuousAt

lemma continuous_H1 (t : ℝ) : Continuous (H1 t) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_H1 t x).continuousAt

lemma hasDerivAt_H2 (t x : ℝ) : HasDerivAt (H2 t) (H1 t x) x :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_H1 t).intervalIntegrable _ _)
    ((continuous_H1 t).stronglyMeasurableAtFilter _ _) (continuous_H1 t).continuousAt

lemma continuous_H2 (t : ℝ) : Continuous (H2 t) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_H2 t x).continuousAt

lemma H1_zero (t : ℝ) : H1 t 0 = 0 := intervalIntegral.integral_same

lemma H2_zero (t : ℝ) : H2 t 0 = 0 := intervalIntegral.integral_same

lemma H1_two (t : ℝ) : H1 t 2 = 0 := by
  unfold H1 fFun c0
  have heq : (fun u : ℝ => ((8 / 9 : ℝ) * Real.cos (t * u) -
      ∫ v in (0 : ℝ)..2, Real.cos (t * v) * gP v) * gP u) =
      fun u => (8 / 9 : ℝ) * (Real.cos (t * u) * gP u) -
        (∫ v in (0 : ℝ)..2, Real.cos (t * v) * gP v) * gP u := by
    ext u; ring
  rw [heq]
  have hci1 : Continuous (fun u : ℝ => (8 / 9 : ℝ) * (Real.cos (t * u) * gP u)) :=
    continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).mul continuous_gP)
  have hci2 : Continuous (fun u : ℝ =>
      (∫ v in (0 : ℝ)..2, Real.cos (t * v) * gP v) * gP u) :=
    continuous_const.mul continuous_gP
  rw [intervalIntegral.integral_sub (hci1.intervalIntegrable _ _) (hci2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hGR0 : ∫ u in (0 : ℝ)..2, gP u = 8 / 9 := by
    have h := GR_zero
    unfold GR at h
    simpa using h
  rw [hGR0]; ring

lemma double_ibp (a t : ℝ) :
    (8 / 9 : ℝ) * (∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.cos (t * u) * gP u) -
      c0 t * GR a =
      a * Real.exp (-a * 2) * H2 t 2 +
        a ^ 2 * ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * H2 t u := by
  have hstep0 :
      (8 / 9 : ℝ) * (∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.cos (t * u) * gP u) -
        c0 t * GR a =
        ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * fFun t u := by
    unfold GR fFun
    have hci1 : Continuous (fun u : ℝ => (8 / 9 : ℝ) * (Real.exp (-a * u) * Real.cos (t * u) * gP u)) :=
      continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_gP)
    have hci2 : Continuous (fun u : ℝ => c0 t * (Real.exp (-a * u) * gP u)) :=
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_gP)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub (hci1.intervalIntegrable _ _) (hci2.intervalIntegrable _ _)]
    congr 1; ext u; ring
  rw [hstep0]
  have hexp_d : ∀ u : ℝ, HasDerivAt (fun x => Real.exp (-a * x)) (-a * Real.exp (-a * u)) u :=
    fun u => (((hasDerivAt_id u).const_mul (-a)).exp).congr_deriv (by simp [mul_comm])
  have hibp1 :
      ∫ u in (0 : ℝ)..2, (Real.exp (-a * u) * fFun t u - a * (Real.exp (-a * u) * H1 t u)) =
        Real.exp (-a * 2) * H1 t 2 - Real.exp (-a * 0) * H1 t 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun x => Real.exp (-a * x) * H1 t x)
          (Real.exp (-a * u) * fFun t u - a * (Real.exp (-a * u) * H1 t u)) u := fun u _ =>
      ((hexp_d u).fun_mul (hasDerivAt_H1 t u)).congr_deriv (by ring)
    have hc : Continuous (fun u =>
        Real.exp (-a * u) * fFun t u - a * (Real.exp (-a * u) * H1 t u)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_fFun t)).sub
        (continuous_const.mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_H1 t)))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have h1_int :
      ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * fFun t u =
        a * ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * H1 t u := by
    have hc1 : Continuous (fun u => Real.exp (-a * u) * fFun t u) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_fFun t)
    have hc2 : Continuous (fun u => a * (Real.exp (-a * u) * H1 t u)) :=
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_H1 t))
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, H1_two, H1_zero] at hibp1
    linarith
  have hibp2 :
      ∫ u in (0 : ℝ)..2, (Real.exp (-a * u) * H1 t u - a * (Real.exp (-a * u) * H2 t u)) =
        Real.exp (-a * 2) * H2 t 2 - Real.exp (-a * 0) * H2 t 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun x => Real.exp (-a * x) * H2 t x)
          (Real.exp (-a * u) * H1 t u - a * (Real.exp (-a * u) * H2 t u)) u := fun u _ =>
      ((hexp_d u).fun_mul (hasDerivAt_H2 t u)).congr_deriv (by ring)
    have hc : Continuous (fun u =>
        Real.exp (-a * u) * H1 t u - a * (Real.exp (-a * u) * H2 t u)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_H1 t)).sub
        (continuous_const.mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_H2 t)))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have h2_int :
      ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * H1 t u =
        Real.exp (-a * 2) * H2 t 2 + a * ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * H2 t u := by
    have hc1 : Continuous (fun u => Real.exp (-a * u) * H1 t u) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_H1 t)
    have hc2 : Continuous (fun u => a * (Real.exp (-a * u) * H2 t u)) :=
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_H2 t))
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, H2_zero] at hibp2
    linarith
  rw [h1_int, h2_int]; ring

lemma H2_eq (t x : ℝ) : H2 t x = (8 / 9 : ℝ) * At t x - c0 t * Bfun x := by
  have hibp :
      ∫ u in (0 : ℝ)..x, ((x - u) * fFun t u - H1 t u) =
        (x - x) * H1 t x - (x - 0) * H1 t 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun v => (x - v) * H1 t v) ((x - u) * fFun t u - H1 t u) u := fun u _ => by
      have hl : HasDerivAt (fun v : ℝ => x - v) (-1) u :=
        ((hasDerivAt_const u x).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact (hl.fun_mul (hasDerivAt_H1 t u)).congr_deriv (by ring)
    have hc : Continuous (fun u => (x - u) * fFun t u - H1 t u) :=
      ((continuous_const.sub continuous_id).mul (continuous_fFun t)).sub (continuous_H1 t)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have hc1 : Continuous (fun u => (x - u) * fFun t u) :=
    (continuous_const.sub continuous_id).mul (continuous_fFun t)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    ((continuous_H1 t).intervalIntegrable _ _), H1_zero] at hibp
  have hH2_eq : H2 t x = ∫ u in (0 : ℝ)..x, (x - u) * fFun t u := by
    unfold H2; linarith
  rw [hH2_eq]
  unfold fFun At Bfun
  have hsplit : (fun u => (x - u) * (((8 / 9 : ℝ) * Real.cos (t * u) - c0 t) * gP u)) =
      fun u => (8 / 9 : ℝ) * ((x - u) * Real.cos (t * u) * gP u) -
        c0 t * ((x - u) * gP u) := by
    ext u; ring
  rw [hsplit]
  have ha1 : Continuous (fun u => (8 / 9 : ℝ) * ((x - u) * Real.cos (t * u) * gP u)) :=
    continuous_const.mul (((continuous_const.sub continuous_id).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_gP)
  have ha2 : Continuous (fun u => c0 t * ((x - u) * gP u)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul continuous_gP)
  rw [intervalIntegral.integral_sub (ha1.intervalIntegrable _ _) (ha2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma Bfun_closed (x : ℝ) :
    Bfun x = 8 / 15 * x ^ 2 - 1 / 9 * x ^ 4 + 1 / 30 * x ^ 5 - 1 / 1260 * x ^ 7 := by
  unfold Bfun
  let F : ℝ → ℝ := fun u =>
    x * ((32 * u - 40 / 3 * u ^ 3 + 5 * u ^ 4 - u ^ 6 / 6) / 30) -
      (16 * u ^ 2 - 10 * u ^ 4 + 4 * u ^ 5 - u ^ 7 / 7) / 30
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x, HasDerivAt F ((x - u) * gP u) u := by
    intro u _
    have hp2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u ^ 1) u := by simpa using hasDerivAt_pow 2 u
    have hp3 : HasDerivAt (fun v : ℝ => v ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
    have hp4 : HasDerivAt (fun v : ℝ => v ^ 4) (4 * u ^ 3) u := by simpa using hasDerivAt_pow 4 u
    have hp5 : HasDerivAt (fun v : ℝ => v ^ 5) (5 * u ^ 4) u := by simpa using hasDerivAt_pow 5 u
    have hp6 : HasDerivAt (fun v : ℝ => v ^ 6) (6 * u ^ 5) u := by simpa using hasDerivAt_pow 6 u
    have hp7 : HasDerivAt (fun v : ℝ => v ^ 7) (7 * u ^ 6) u := by simpa using hasDerivAt_pow 7 u
    have ha := (((((hasDerivAt_id u).const_mul (32 : ℝ)).fun_sub
      (hp3.const_mul (40 / 3 : ℝ))).fun_add (hp4.const_mul (5 : ℝ))).fun_sub
      (hp6.div_const (6 : ℝ))).div_const (30 : ℝ)
    have hb := ((((hp2.const_mul (16 : ℝ)).fun_sub (hp4.const_mul (10 : ℝ))).fun_add
      (hp5.const_mul (4 : ℝ))).fun_sub (hp7.div_const (7 : ℝ))).div_const (30 : ℝ)
    exact ((ha.const_mul x).fun_sub hb).congr_deriv (by rw [gP_expanded]; ring)
  have hc : Continuous (fun u => (x - u) * gP u) :=
    (continuous_const.sub continuous_id).mul continuous_gP
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  dsimp only [F]; ring

lemma Bfun_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : 0 ≤ Bfun x := by
  unfold Bfun
  exact intervalIntegral.integral_nonneg hx0 fun u hu =>
    mul_nonneg (by linarith [hu.2]) (gP_nonneg hu.1 (by linarith [hu.2, hx2]))

lemma Bfun_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : Bfun x ≤ 8 / 15 * x ^ 2 := by
  rw [Bfun_closed]
  have h1 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
  have h2 : 0 ≤ 140 - 42 * x + x ^ 3 := by
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    linarith
  have h3 : 0 ≤ x ^ 4 * (140 - 42 * x + x ^ 3) / 1260 := by positivity
  linarith

def F0 (t u : ℝ) : ℝ :=
  (gP u / t - gP2 u / t ^ 3 + gP4 u / t ^ 5) * Real.sin (t * u) +
    (gP1 u / t ^ 2 - gP3 u / t ^ 4 + gP5 u / t ^ 6) * Real.cos (t * u)

lemma hasDerivAt_F0 {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    HasDerivAt (F0 t) (Real.cos (t * u) * gP u) u := by
  unfold F0
  have htu : HasDerivAt (fun x => t * x) t u := by
    simpa using (hasDerivAt_id u).const_mul t
  have hsin : HasDerivAt (fun x => Real.sin (t * x)) (Real.cos (t * u) * t) u :=
    (Real.hasDerivAt_sin (t * u)).comp u htu
  have hcos : HasDerivAt (fun x => Real.cos (t * x)) (-Real.sin (t * u) * t) u :=
    (Real.hasDerivAt_cos (t * u)).comp u htu
  have hA : HasDerivAt (fun x => gP x / t - gP2 x / t ^ 3 + gP4 x / t ^ 5)
      (gP1 u / t - gP3 u / t ^ 3 + gP5 u / t ^ 5) u :=
    (((hasDerivAt_gP u).div_const t).fun_sub ((hasDerivAt_gP2 u).div_const (t ^ 3))).fun_add
      ((hasDerivAt_gP4 u).div_const (t ^ 5))
  have hB : HasDerivAt (fun x => gP1 x / t ^ 2 - gP3 x / t ^ 4 + gP5 x / t ^ 6)
      (gP2 u / t ^ 2 - gP4 u / t ^ 4 + 0 / t ^ 6) u :=
    (((hasDerivAt_gP1 u).div_const (t ^ 2)).fun_sub ((hasDerivAt_gP3 u).div_const (t ^ 4))).fun_add
      ((hasDerivAt_const u (-4 : ℝ)).div_const (t ^ 6))
  exact ((hA.fun_mul hsin).fun_add (hB.fun_mul hcos)).congr_deriv (by field_simp [ht]; ring)

lemma integral_cos_gP_eq {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, Real.cos (t * u) * gP u = F0 t x - F0 t 0 := by
  have hc : Continuous (fun u => Real.cos (t * u) * gP u) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_gP
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_F0 ht u) (hc.intervalIntegrable _ _)

lemma c0_closed {t : ℝ} (ht : t ≠ 0) :
    c0 t = 8 * (Real.sin t - t * Real.cos t) ^ 2 / t ^ 6 := by
  unfold c0
  rw [integral_cos_gP_eq ht 2]
  unfold F0 gP gP1 gP2 gP3 gP4 gP5
  have h2t : t * 2 = 2 * t := by ring
  rw [h2t, Real.sin_two_mul, Real.cos_two_mul]
  have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp [ht]
  have hexp : (Real.sin t - t * Real.cos t) ^ 2 =
      Real.sin t ^ 2 - 2 * t * Real.sin t * Real.cos t + t ^ 2 * Real.cos t ^ 2 := by ring
  rw [hexp, hsc]; ring

lemma c0_nonneg {t : ℝ} (ht : t ≠ 0) : 0 ≤ c0 t := by
  rw [c0_closed ht]
  positivity

lemma c0_le_eight_ninths (t : ℝ) : c0 t ≤ 8 / 9 := by
  unfold c0
  have hGR0 : ∫ u in (0 : ℝ)..2, gP u = 8 / 9 := by
    have h := GR_zero; unfold GR at h; simpa using h
  rw [← hGR0]
  have hc1 : Continuous (fun u => Real.cos (t * u) * gP u) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_gP
  exact intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
    (continuous_gP.intervalIntegrable _ _) fun u hu => by
      have hg := gP_nonneg hu.1 hu.2
      have hcos := Real.cos_le_one (t * u)
      nlinarith only [hg, hcos]

lemma c0_le_cs {t : ℝ} (ht : t ≠ 0) : c0 t ≤ 8 * (1 + t ^ 2) / t ^ 6 := by
  rw [c0_closed ht]
  have hcs : (Real.sin t - t * Real.cos t) ^ 2 ≤ 1 + t ^ 2 := by
    have h1 := sq_nonneg (t * Real.sin t + Real.cos t)
    have h2 := Real.sin_sq_add_cos_sq t
    nlinarith only [h1, h2]
  have ht6 : (0 : ℝ) < t ^ 6 := by positivity
  exact div_le_div_of_nonneg_right (by linarith) ht6.le

def Aclosed (t x : ℝ) : ℝ :=
  (16 / (15 * t ^ 2) + (4 * x + 8) / t ^ 4 + 4 * x / t ^ 6) +
    (-gP x / t ^ 2 + 3 * gP2 x / t ^ 4 - 5 * gP4 x / t ^ 6) * Real.cos (t * x) +
    (2 * gP1 x / t ^ 3 - 4 * gP3 x / t ^ 5 + 6 * gP5 x / t ^ 7) * Real.sin (t * x)

lemma Aclosed_zero (t : ℝ) : Aclosed t 0 = 0 := by
  unfold Aclosed gP gP1 gP2 gP3 gP4 gP5
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  ring

lemma hasDerivAt_Aclosed {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    HasDerivAt (Aclosed t) (F0 t x - F0 t 0) x := by
  unfold Aclosed
  have htu : HasDerivAt (fun v => t * v) t x := by
    simpa using (hasDerivAt_id x).const_mul t
  have hcos : HasDerivAt (fun v => Real.cos (t * v)) (-Real.sin (t * x) * t) x :=
    (Real.hasDerivAt_cos (t * x)).comp x htu
  have hsin : HasDerivAt (fun v => Real.sin (t * v)) (Real.cos (t * x) * t) x :=
    (Real.hasDerivAt_sin (t * x)).comp x htu
  have hlin : HasDerivAt (fun v => 16 / (15 * t ^ 2) + (4 * v + 8) / t ^ 4 + 4 * v / t ^ 6)
      (0 + (4 * 1 + 0) / t ^ 4 + 4 * 1 / t ^ 6) x := by
    have h1 := ((hasDerivAt_id x).const_mul (4 : ℝ)).fun_add (hasDerivAt_const x (8 : ℝ))
    have h2 := ((hasDerivAt_id x).const_mul (4 : ℝ)).div_const (t ^ 6)
    exact ((hasDerivAt_const x (16 / (15 * t ^ 2))).fun_add (h1.div_const (t ^ 4))).fun_add h2
  have hC : HasDerivAt (fun v => -gP v / t ^ 2 + 3 * gP2 v / t ^ 4 - 5 * gP4 v / t ^ 6)
      (-gP1 x / t ^ 2 + 3 * gP3 x / t ^ 4 - 5 * gP5 x / t ^ 6) x :=
    ((((hasDerivAt_gP x).fun_neg.div_const (t ^ 2)).fun_add
      (((hasDerivAt_gP2 x).const_mul 3).div_const (t ^ 4))).fun_sub
      (((hasDerivAt_gP4 x).const_mul 5).div_const (t ^ 6)))
  have hS : HasDerivAt (fun v => 2 * gP1 v / t ^ 3 - 4 * gP3 v / t ^ 5 + 6 * gP5 v / t ^ 7)
      (2 * gP2 x / t ^ 3 - 4 * gP4 x / t ^ 5 + 6 * 0 / t ^ 7) x :=
    (((((hasDerivAt_gP1 x).const_mul 2).div_const (t ^ 3)).fun_sub
      (((hasDerivAt_gP3 x).const_mul 4).div_const (t ^ 5))).fun_add
      (((hasDerivAt_const x (-4 : ℝ)).const_mul 6).div_const (t ^ 7)))
  have htot := (hlin.fun_add (hC.fun_mul hcos)).fun_add (hS.fun_mul hsin)
  exact htot.congr_deriv (by
    have hF00 : F0 t 0 = -(4 / t ^ 4 + 4 / t ^ 6) := by
      unfold F0 gP gP1 gP2 gP3 gP4 gP5
      simp only [mul_zero, Real.sin_zero, Real.cos_zero]
      ring
    rw [hF00]
    unfold F0
    field_simp [ht]
    ring)

lemma At_closed {t : ℝ} (ht : t ≠ 0) (x : ℝ) : At t x = Aclosed t x := by
  let G0 : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, Real.cos (t * u) * gP u
  have hc0 : Continuous (fun u => Real.cos (t * u) * gP u) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_gP
  have hG0d : ∀ v, HasDerivAt G0 (Real.cos (t * v) * gP v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hc0.intervalIntegrable _ _)
      (hc0.stronglyMeasurableAtFilter _ _) hc0.continuousAt
  have hG0c : Continuous G0 :=
    continuous_iff_continuousAt.mpr fun v => (hG0d v).continuousAt
  have hibp :
      ∫ u in (0 : ℝ)..x, ((x - u) * Real.cos (t * u) * gP u - G0 u) =
        (x - x) * G0 x - (x - 0) * G0 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun v => (x - v) * G0 v) ((x - u) * Real.cos (t * u) * gP u - G0 u) u :=
      fun u _ => by
        have hl : HasDerivAt (fun v : ℝ => x - v) (-1) u :=
          ((hasDerivAt_const u x).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)
        exact (hl.fun_mul (hG0d u)).congr_deriv (by ring)
    have hc : Continuous (fun u => (x - u) * Real.cos (t * u) * gP u - G0 u) :=
      (((continuous_const.sub continuous_id).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_gP).sub hG0c
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have hci : Continuous (fun u => (x - u) * Real.cos (t * u) * gP u) :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_gP
  have hG00 : G0 0 = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_sub (hci.intervalIntegrable _ _) (hG0c.intervalIntegrable _ _),
    hG00] at hibp
  have hAt_eq : At t x = ∫ v in (0 : ℝ)..x, (F0 t v - F0 t 0) := by
    have h1 : At t x = ∫ v in (0 : ℝ)..x, G0 v := by unfold At; linarith
    rw [h1]
    congr 1; ext v
    exact integral_cos_gP_eq ht v
  rw [hAt_eq]
  have hFc : Continuous (fun v => F0 t v - F0 t 0) :=
    (continuous_iff_continuousAt.mpr fun v => (hasDerivAt_F0 ht v).continuousAt).sub continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_Aclosed ht v) (hFc.intervalIntegrable _ _), Aclosed_zero, sub_zero]

/-! ### 4. Regime 1: `π / 2 < t ≤ 19 / 5` (unimodality of `H2` + `H2 2 ≥ 0`) -/

def P0 (t : ℝ) : ℝ := 112 * t ^ 5 + 1056 * t ^ 3 + 216 * t
def Pc (t : ℝ) : ℝ := -624 * t ^ 3 + 4824 * t
def Ps (t : ℝ) : ℝ := 2928 * t ^ 2 - 2520

lemma H2_two_eq {t : ℝ} (ht : t ≠ 0) :
    H2 t 2 = (8 / (9 * 105 * t ^ 7)) * (P0 t + Pc t * Real.cos (2 * t) + Ps t * Real.sin (2 * t)) := by
  rw [H2_eq, At_closed ht 2, Bfun_closed 2, c0_closed ht]
  unfold Aclosed P0 Pc Ps gP gP1 gP2 gP3 gP4 gP5
  have h2t : t * 2 = 2 * t := by ring
  rw [h2t, Real.sin_two_mul, Real.cos_two_mul]
  have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  have hexp : (Real.sin t - t * Real.cos t) ^ 2 =
      Real.sin t ^ 2 - 2 * t * Real.sin t * Real.cos t + t ^ 2 * Real.cos t ^ 2 := by ring
  rw [hexp, hsc]
  field_simp [ht]
  ring

lemma H2_two_nonneg_1a {t : ℝ} (ht1 : Real.pi / 2 < t) (ht2 : t ≤ 9 / 5) :
    0 ≤ H2 t 2 := by
  have ht0 : 0 < t := by linarith [Real.pi_pos]
  rw [H2_two_eq ht0.ne']
  apply mul_nonneg (by positivity)
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have ht_lo : (157 / 100 : ℝ) ≤ t := by linarith
  have hPc_pos : 0 ≤ Pc t := by
    unfold Pc
    have h1 : t ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := by nlinarith only [ht0, ht2]
    nlinarith only [ht0, h1]
  have hPs_pos : 0 ≤ Ps t := by
    unfold Ps
    have h1 : (157 / 100 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith only [ht_lo]
    linarith
  have hcos_lb : -1 ≤ Real.cos (2 * t) := Real.neg_one_le_cos (2 * t)
  have hu_nn : 0 ≤ 2 * t - Real.pi := by linarith
  have hsin_lb : -(2 * t - 314 / 100) ≤ Real.sin (2 * t) := by
    have hshift : Real.sin (2 * t) = -Real.sin (2 * t - Real.pi) := by
      conv_lhs => rw [show 2 * t = (2 * t - Real.pi) + Real.pi by ring]
      rw [Real.sin_add_pi]
    have hle : Real.sin (2 * t - Real.pi) ≤ 2 * t - Real.pi := Real.sin_le hu_nn
    linarith
  have hcomb : P0 t - Pc t - (2 * t - 314 / 100) * Ps t ≤
      P0 t + Pc t * Real.cos (2 * t) + Ps t * Real.sin (2 * t) := by
    nlinarith only [hPc_pos, hPs_pos, hcos_lb, hsin_lb]
  have hbern : 0 ≤ P0 t - Pc t - (2 * t - 314 / 100) * Ps t := by
    have heq : P0 t - Pc t - (2 * t - 314 / 100) * Ps t =
        (3352169566384 / 6436343 : ℝ) * ((9 / 5 : ℝ) - t) ^ 5 +
        (20953866340800 / 6436343 : ℝ) * (t - (157 / 100 : ℝ)) * ((9 / 5 : ℝ) - t) ^ 4 +
        (47045307744000 / 6436343 : ℝ) * (t - (157 / 100 : ℝ)) ^ 2 * ((9 / 5 : ℝ) - t) ^ 3 +
        (48762219840000 / 6436343 : ℝ) * (t - (157 / 100 : ℝ)) ^ 3 * ((9 / 5 : ℝ) - t) ^ 2 +
        (23467737600000 / 6436343 : ℝ) * (t - (157 / 100 : ℝ)) ^ 4 * ((9 / 5 : ℝ) - t) +
        (4149849600000 / 6436343 : ℝ) * (t - (157 / 100 : ℝ)) ^ 5 := by
      unfold P0 Pc Ps; ring
    rw [heq]
    have h1 : 0 ≤ t - (157 / 100 : ℝ) := by linarith
    have h2 : 0 ≤ (9 / 5 : ℝ) - t := by linarith
    positivity
  linarith

lemma H2_two_nonneg_1b {t : ℝ} (ht1 : 9 / 5 ≤ t) (ht2 : t ≤ 19 / 5) :
    0 ≤ H2 t 2 := by
  have ht0 : 0 < t := by linarith
  rw [H2_two_eq ht0.ne']
  apply mul_nonneg (by positivity)
  have hP0_pos : 0 ≤ P0 t := by unfold P0; positivity
  have hsq : Pc t ^ 2 + Ps t ^ 2 ≤ P0 t ^ 2 := by
    have hbern : 0 ≤ P0 t ^ 2 - Pc t ^ 2 - Ps t ^ 2 := by
      have heq : P0 t ^ 2 - Pc t ^ 2 - Ps t ^ 2 =
          (165160019871 / 156250000 : ℝ) * ((19 / 5 : ℝ) - t) ^ 10 +
          (4715675628111 / 15625000 : ℝ) * (t - (9 / 5 : ℝ)) * ((19 / 5 : ℝ) - t) ^ 9 +
          (127359375065559 / 31250000 : ℝ) * (t - (9 / 5 : ℝ)) ^ 2 * ((19 / 5 : ℝ) - t) ^ 8 +
          (98159671384173 / 3906250 : ℝ) * (t - (9 / 5 : ℝ)) ^ 3 * ((19 / 5 : ℝ) - t) ^ 7 +
          (1431072124743051 / 15625000 : ℝ) * (t - (9 / 5 : ℝ)) ^ 4 * ((19 / 5 : ℝ) - t) ^ 6 +
          (8470097538655473 / 39062500 : ℝ) * (t - (9 / 5 : ℝ)) ^ 5 * ((19 / 5 : ℝ) - t) ^ 5 +
          (5398313237379531 / 15625000 : ℝ) * (t - (9 / 5 : ℝ)) ^ 6 * ((19 / 5 : ℝ) - t) ^ 4 +
          (1446919461321453 / 3906250 : ℝ) * (t - (9 / 5 : ℝ)) ^ 7 * ((19 / 5 : ℝ) - t) ^ 3 +
          (8053865685863319 / 31250000 : ℝ) * (t - (9 / 5 : ℝ)) ^ 8 * ((19 / 5 : ℝ) - t) ^ 2 +
          (1650777551543631 / 15625000 : ℝ) * (t - (9 / 5 : ℝ)) ^ 9 * ((19 / 5 : ℝ) - t) +
          (3040303648674271 / 156250000 : ℝ) * (t - (9 / 5 : ℝ)) ^ 10 := by
        unfold P0 Pc Ps; ring
      rw [heq]
      have h1 : 0 ≤ t - (9 / 5 : ℝ) := by linarith
      have h2 : 0 ≤ (19 / 5 : ℝ) - t := by linarith
      positivity
    linarith
  have hcs : (Pc t * Real.cos (2 * t) + Ps t * Real.sin (2 * t)) ^ 2 ≤ Pc t ^ 2 + Ps t ^ 2 := by
    have h1 := sq_nonneg (Pc t * Real.sin (2 * t) - Ps t * Real.cos (2 * t))
    have h2 := Real.sin_sq_add_cos_sq (2 * t)
    nlinarith only [h1, h2]
  nlinarith only [hP0_pos, hsq, hcs]

lemma H2_nonneg_regime1 {t : ℝ} (ht1 : Real.pi / 2 < t) (ht2 : t ≤ 19 / 5)
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : 0 ≤ H2 t x := by
  have ht0 : 0 < t := by linarith [Real.pi_pos]
  let r0 : ℝ := (9 / 8 : ℝ) * c0 t
  have hr0_nn : 0 ≤ r0 := mul_nonneg (by norm_num) (c0_nonneg ht0.ne')
  have hr0_le1 : r0 ≤ 1 := by
    have := c0_le_eight_ninths t; dsimp only [r0]; linarith
  let θ1 : ℝ := Real.arccos r0
  have hθ1_nn : 0 ≤ θ1 := Real.arccos_nonneg r0
  have hθ1_le : θ1 ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr0_nn
  have hcos_θ1 : Real.cos θ1 = r0 := Real.cos_arccos (by linarith) hr0_le1
  let a1 : ℝ := θ1 / t
  let a2 : ℝ := min 2 ((2 * Real.pi - θ1) / t)
  have ha1_nn : 0 ≤ a1 := div_nonneg hθ1_nn ht0.le
  have ha1_lt1 : a1 < 1 := (div_lt_one ht0).mpr (lt_of_le_of_lt hθ1_le ht1)
  have ha1_le_a2 : a1 ≤ a2 := le_min (by linarith)
    (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) ht0.le)
  have ha2_le2 : a2 ≤ 2 := min_le_left _ _
  have hf_eq : ∀ u, fFun t u = (8 / 9 : ℝ) * (Real.cos (t * u) - r0) * gP u := fun u => by
    unfold fFun; dsimp only [r0]; ring
  have hmono1 : MonotoneOn (H1 t) (Set.Icc 0 a1) :=
    monotoneOn_Icc_of_hasDerivAt (hasDerivAt_H1 t) fun u hu => by
      rw [hf_eq]
      have htu0 : 0 ≤ t * u := mul_nonneg ht0.le hu.1
      have htu1 : t * u ≤ θ1 := by
        have := mul_le_mul_of_nonneg_left hu.2 ht0.le
        rwa [mul_div_cancel₀ _ ht0.ne'] at this
      have hcos : r0 ≤ Real.cos (t * u) := by
        rw [← hcos_θ1]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨htu0, by linarith [hθ1_le, Real.pi_pos]⟩
          ⟨hθ1_nn, by linarith [hθ1_le, Real.pi_pos]⟩ htu1
      have hg : 0 ≤ gP u := gP_nonneg hu.1 (by linarith [hu.2, ha1_lt1])
      nlinarith only [hcos, hg]
  have hH1_nn1 : ∀ u ∈ Set.Icc 0 a1, 0 ≤ H1 t u := fun u hu => by
    have := hmono1 ⟨le_rfl, ha1_nn⟩ hu hu.1
    rwa [H1_zero] at this
  have hanti2 : AntitoneOn (H1 t) (Set.Icc a1 a2) :=
    antitoneOn_Icc_of_hasDerivAt (hasDerivAt_H1 t) fun u hu => by
      rw [hf_eq]
      have htu1 : θ1 ≤ t * u := by
        have := mul_le_mul_of_nonneg_left hu.1 ht0.le
        rwa [mul_div_cancel₀ _ ht0.ne'] at this
      have htu2 : t * u ≤ 2 * Real.pi - θ1 := by
        have h2 : u ≤ (2 * Real.pi - θ1) / t := le_trans hu.2 (min_le_right _ _)
        have := mul_le_mul_of_nonneg_left h2 ht0.le
        rwa [mul_div_cancel₀ _ ht0.ne'] at this
      have hcos : Real.cos (t * u) ≤ r0 := by
        rw [← hcos_θ1]
        by_cases hpi : t * u ≤ Real.pi
        · exact Real.strictAntiOn_cos.antitoneOn
            ⟨hθ1_nn, by linarith [hθ1_le, Real.pi_pos]⟩
            ⟨by linarith, hpi⟩ htu1
        · push Not at hpi
          have hsym : Real.cos (t * u) = Real.cos (2 * Real.pi - t * u) := by
            rw [show 2 * Real.pi - t * u = -(t * u - 2 * Real.pi) by ring,
              Real.cos_neg, Real.cos_sub_two_pi]
          rw [hsym]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨hθ1_nn, by linarith [hθ1_le, Real.pi_pos]⟩
            ⟨by linarith, by linarith⟩ (by linarith)
      have hg : 0 ≤ gP u := gP_nonneg (by linarith [ha1_nn, hu.1]) (by linarith [hu.2, ha2_le2])
      nlinarith only [hcos, hg]
  have hmono3 : MonotoneOn (H1 t) (Set.Icc a2 2) :=
    monotoneOn_Icc_of_hasDerivAt (hasDerivAt_H1 t) fun u hu => by
      rw [hf_eq]
      have hg : 0 ≤ gP u := gP_nonneg (by linarith [ha1_nn, ha1_le_a2, hu.1]) hu.2
      by_cases ha2_eq : a2 = 2
      · have hu2 : u = 2 := by linarith [hu.1, hu.2]
        subst hu2
        have : gP 2 = 0 := by unfold gP; norm_num
        rw [this, mul_zero]
      · have ha2_val : a2 = (2 * Real.pi - θ1) / t := by
          dsimp only [a2] at ha2_eq ⊢
          rcases min_cases (2 : ℝ) ((2 * Real.pi - θ1) / t) with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h ha2_eq
          · exact h
        have htu_lo : 2 * Real.pi - θ1 ≤ t * u := by
          have := mul_le_mul_of_nonneg_left hu.1 ht0.le
          rwa [ha2_val, mul_div_cancel₀ _ ht0.ne'] at this
        have htu_hi : t * u ≤ 2 * t := by nlinarith only [ht0, hu.2]
        have hcos : r0 ≤ Real.cos (t * u) := by
          by_cases h2pi : t * u ≤ 2 * Real.pi
          · rw [← hcos_θ1]
            have hsym : Real.cos (t * u) = Real.cos (2 * Real.pi - t * u) := by
              rw [show 2 * Real.pi - t * u = -(t * u - 2 * Real.pi) by ring,
                Real.cos_neg, Real.cos_sub_two_pi]
            rw [hsym]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith, by linarith [hθ1_le, Real.pi_pos]⟩
              ⟨hθ1_nn, by linarith [hθ1_le, Real.pi_pos]⟩ (by linarith)
          · push Not at h2pi
            have ht_gt_pi : Real.pi < t := by linarith
            have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
            have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
            have hcos_ge : Real.cos (2 * t - 2 * Real.pi) ≤ Real.cos (t * u) := by
              have hper : Real.cos (t * u) = Real.cos (t * u - 2 * Real.pi) := by
                rw [Real.cos_sub_two_pi]
              rw [hper]
              exact Real.strictAntiOn_cos.antitoneOn
                ⟨by linarith, by linarith⟩
                ⟨by linarith, by linarith⟩ (by linarith)
            have hcos_jor : 5 - 4 * t / Real.pi ≤ Real.cos (2 * t - 2 * Real.pi) := by
              have hsin_eq : Real.cos (2 * t - 2 * Real.pi) =
                  Real.sin (Real.pi / 2 - (2 * t - 2 * Real.pi)) := by
                rw [Real.sin_pi_div_two_sub]
              rw [hsin_eq]
              have hj := jordan_sin (θ := Real.pi / 2 - (2 * t - 2 * Real.pi))
                (by linarith) (by linarith)
              have hsimp : (2 / Real.pi) * (Real.pi / 2 - (2 * t - 2 * Real.pi)) =
                  5 - 4 * t / Real.pi := by
                field_simp [Real.pi_ne_zero]; ring
              linarith
            have hr0_ub : r0 ≤ 9 * (1 + t ^ 2) / t ^ 6 := by
              have hcs := c0_le_cs ht0.ne'
              calc r0 = (9 / 8 : ℝ) * c0 t := rfl
                _ ≤ (9 / 8 : ℝ) * (8 * (1 + t ^ 2) / t ^ 6) := by linarith
                _ = 9 * (1 + t ^ 2) / t ^ 6 := by ring
            have h5_lb : (15 / 100 : ℝ) ≤ 5 - 4 * t / Real.pi := by
              have hdiv : 4 * t / Real.pi ≤ 4 * (19 / 5 : ℝ) / (314 / 100 : ℝ) := by
                rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
                nlinarith only [ht2, hpi_gt, ht0]
              linarith
            have hr_ub2 : 9 * (1 + t ^ 2) / t ^ 6 ≤ (11 / 100 : ℝ) := by
              have ht_gt : (314 / 100 : ℝ) < t := by linarith
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < t ^ 6)]
              have ht2_ge : (314 / 100 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith only [ht_gt]
              have ht4_ge : (314 / 100 : ℝ) ^ 4 ≤ t ^ 4 := by nlinarith only [ht2_ge]
              have ht6_ge : (314 / 100 : ℝ) ^ 6 ≤ t ^ 6 := by
                have h1 : (314 / 100 : ℝ) ^ 4 * (314 / 100 : ℝ) ^ 2 ≤ t ^ 4 * t ^ 2 :=
                  mul_le_mul ht4_ge ht2_ge (by positivity) (by positivity)
                linarith
              have hpow : t ^ 2 * (314 / 100 : ℝ) ^ 4 ≤ t ^ 6 := by
                have := mul_le_mul_of_nonneg_left ht4_ge (sq_nonneg t)
                linarith
              nlinarith only [ht6_ge, hpow]
            linarith
        nlinarith only [hcos, hg]
  have hH1_np3 : ∀ u ∈ Set.Icc a2 2, H1 t u ≤ 0 := fun u hu => by
    have := hmono3 hu ⟨ha2_le2, le_rfl⟩ hu.2
    rwa [H1_two] at this
  have hH2_2 : 0 ≤ H2 t 2 := by
    by_cases hsplit : t ≤ 9 / 5
    · exact H2_two_nonneg_1a ht1 hsplit
    · exact H2_two_nonneg_1b (le_of_not_ge hsplit) ht2
  have hdiff : H2 t 2 - H2 t x = ∫ u in x..2, H1 t u := by
    unfold H2
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := x) (c := 2)
      ((continuous_H1 t).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      ((continuous_H1 t).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    linarith
  by_cases hx_a1 : x ≤ a1
  · unfold H2
    exact intervalIntegral.integral_nonneg hx0 fun u hu =>
      hH1_nn1 u ⟨hu.1, le_trans hu.2 hx_a1⟩
  · push Not at hx_a1
    by_cases hx_a2 : a2 ≤ x
    · have hnp : ∫ u in x..2, H1 t u ≤ 0 :=
        integral_nonpos_of_nonpos hx2 fun u hu =>
          hH1_np3 u ⟨le_trans hx_a2 hu.1, hu.2⟩
      linarith
    · push Not at hx_a2
      by_cases hH1x : 0 ≤ H1 t x
      · unfold H2
        exact intervalIntegral.integral_nonneg hx0 fun u hu => by
          by_cases hu1 : u ≤ a1
          · exact hH1_nn1 u ⟨hu.1, hu1⟩
          · have := hanti2 ⟨le_of_not_ge hu1, le_trans hu.2 hx_a2.le⟩
              ⟨hx_a1.le, hx_a2.le⟩ hu.2
            linarith
      · have hnp : ∫ u in x..2, H1 t u ≤ 0 :=
          integral_nonpos_of_nonpos hx2 fun u hu => by
            by_cases hu2 : u ≤ a2
            · have := hanti2 ⟨hx_a1.le, hx_a2.le⟩
                ⟨le_trans hx_a1.le hu.1, hu2⟩ hu.1
              linarith
            · exact hH1_np3 u ⟨le_of_not_ge hu2, hu.2⟩
        linarith

/-! ### 5. Regime 2: `19 / 5 ≤ t` -/

lemma H2_nonneg_regime2a {t x : ℝ} (ht : 19 / 5 ≤ t) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / t) :
    0 ≤ H2 t x := by
  have ht0 : 0 < t := by linarith
  have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hx1 : x ≤ 1 := by
    have hdiv : Real.pi / t ≤ (315 / 100 : ℝ) / (19 / 5 : ℝ) :=
      div_le_div₀ (by norm_num) hpi_lt.le (by norm_num : (0 : ℝ) < 19 / 5) ht
    linarith
  have hx2 : x ≤ 2 := by linarith
  let Ct : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, (x - u) * Real.cos (t * u)
  have hCt_c : Continuous (fun u => (x - u) * Real.cos (t * u)) :=
    (continuous_const.sub continuous_id).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hCt_d : ∀ v, HasDerivAt Ct ((x - v) * Real.cos (t * v)) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hCt_c.intervalIntegrable _ _)
      (hCt_c.stronglyMeasurableAtFilter _ _) hCt_c.continuousAt
  have hCt_cont : Continuous Ct :=
    continuous_iff_continuousAt.mpr fun v => (hCt_d v).continuousAt
  have hCt_0 : Ct 0 = 0 := intervalIntegral.integral_same
  have hCt_x : Ct x = (1 - Real.cos (t * x)) / t ^ 2 := by
    let G : ℝ → ℝ := fun u => (x - u) / t * Real.sin (t * u) - Real.cos (t * u) / t ^ 2
    have hGd : ∀ u ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G ((x - u) * Real.cos (t * u)) u := by
      intro u _
      have htu : HasDerivAt (fun v => t * v) t u := by
        simpa using (hasDerivAt_id u).const_mul t
      have hsin : HasDerivAt (fun v => Real.sin (t * v)) (Real.cos (t * u) * t) u :=
        (Real.hasDerivAt_sin (t * u)).comp u htu
      have hcos : HasDerivAt (fun v => Real.cos (t * v)) (-Real.sin (t * u) * t) u :=
        (Real.hasDerivAt_cos (t * u)).comp u htu
      have hl : HasDerivAt (fun v => (x - v) / t) (-1 / t) u :=
        (((hasDerivAt_const u x).fun_sub (hasDerivAt_id u)).div_const t).congr_deriv (by ring)
      exact ((hl.fun_mul hsin).fun_sub (hcos.div_const (t ^ 2))).congr_deriv
        (by field_simp [ht0.ne']; ring)
    dsimp only [Ct]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hCt_c.intervalIntegrable _ _)]
    dsimp only [G]
    simp only [sub_self, zero_div, zero_mul, zero_sub, mul_zero, Real.sin_zero, Real.cos_zero]
    ring
  have hCt_x_nn : 0 ≤ Ct x := by
    rw [hCt_x]
    exact div_nonneg (by linarith [Real.cos_le_one (t * x)]) (sq_nonneg t)
  have hCt_nn : ∀ v ∈ Set.Icc (0 : ℝ) x, 0 ≤ Ct v := by
    let m0 : ℝ := min x (Real.pi / (2 * t))
    have hm0_nn : 0 ≤ m0 := le_min hx0 (by positivity)
    have hmono : MonotoneOn Ct (Set.Icc 0 m0) :=
      monotoneOn_Icc_of_hasDerivAt hCt_d fun u hu => by
        have htu0 : 0 ≤ t * u := mul_nonneg ht0.le hu.1
        have htu1 : t * u ≤ Real.pi / 2 := by
          have h1 : u ≤ Real.pi / (2 * t) := le_trans hu.2 (min_le_right _ _)
          have := mul_le_mul_of_nonneg_left h1 ht0.le
          have hsimp : t * (Real.pi / (2 * t)) = Real.pi / 2 := by
            field_simp [ht0.ne']
          linarith
        have hcos : 0 ≤ Real.cos (t * u) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htu1⟩
        exact mul_nonneg (by linarith [hu.2, min_le_left x (Real.pi / (2 * t))]) hcos
    have hanti : AntitoneOn Ct (Set.Icc m0 x) :=
      antitoneOn_Icc_of_hasDerivAt hCt_d fun u hu => by
        by_cases hm_eq : m0 = x
        · have hux : u = x := by linarith [hu.1, hu.2]
          subst hux; simp
        · have hm_val : m0 = Real.pi / (2 * t) := by
            dsimp only [m0] at hm_eq ⊢
            rcases min_cases x (Real.pi / (2 * t)) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hm_eq
            · exact h
          have htu_lo : Real.pi / 2 ≤ t * u := by
            have := mul_le_mul_of_nonneg_left hu.1 ht0.le
            have hsimp : t * (Real.pi / (2 * t)) = Real.pi / 2 := by
              field_simp [ht0.ne']
            rw [hm_val, hsimp] at this; exact this
          have htu_hi : t * u ≤ Real.pi := by
            have := mul_le_mul_of_nonneg_left (le_trans hu.2 hxpi) ht0.le
            rwa [mul_div_cancel₀ _ ht0.ne'] at this
          have hcos : Real.cos (t * u) ≤ 0 := by
            rw [← Real.cos_pi_div_two]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], htu_hi⟩ htu_lo
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) hcos
    intro v hv
    by_cases hvm : v ≤ m0
    · have := hmono ⟨le_rfl, hm0_nn⟩ ⟨hv.1, hvm⟩ hv.1
      rwa [hCt_0] at this
    · have := hanti ⟨le_of_not_ge hvm, hv.2⟩ ⟨min_le_left _ _, le_rfl⟩ hv.2
      linarith
  have hAt_lb : Ct x * gP x ≤ At t x := by
    have hibp :
        ∫ v in (0 : ℝ)..x, ((x - v) * Real.cos (t * v) * gP v + Ct v * gP1 v) =
          Ct x * gP x - Ct 0 * gP 0 := by
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun u => Ct u * gP u)
            ((x - v) * Real.cos (t * v) * gP v + Ct v * gP1 v) v := fun v _ =>
        (hCt_d v).fun_mul (hasDerivAt_gP v)
      have hc : Continuous (fun v => (x - v) * Real.cos (t * v) * gP v + Ct v * gP1 v) :=
        (hCt_c.mul continuous_gP).add
          (hCt_cont.mul (continuous_iff_continuousAt.mpr fun v => (hasDerivAt_gP1 v).continuousAt))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
    have hci1 : Continuous (fun v => (x - v) * Real.cos (t * v) * gP v) := hCt_c.mul continuous_gP
    have hci2 : Continuous (fun v => Ct v * gP1 v) :=
      hCt_cont.mul (continuous_iff_continuousAt.mpr fun v => (hasDerivAt_gP1 v).continuousAt)
    rw [intervalIntegral.integral_add (hci1.intervalIntegrable _ _) (hci2.intervalIntegrable _ _),
      hCt_0, zero_mul, sub_zero] at hibp
    have hnp : ∫ v in (0 : ℝ)..x, Ct v * gP1 v ≤ 0 :=
      integral_nonpos_of_nonpos hx0 fun v hv =>
        mul_nonpos_of_nonneg_of_nonpos (hCt_nn v hv) (gP1_nonpos hv.1)
    unfold At; linarith
  have hCt_jor : (2 / Real.pi ^ 2) * x ^ 2 ≤ Ct x := by
    rw [hCt_x]
    have htrig : 1 - Real.cos (t * x) = 2 * Real.sin (t * x / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (t * x / 2)
      have h2 := Real.sin_sq_add_cos_sq (t * x / 2)
      have h3 : 2 * (t * x / 2) = t * x := by ring
      rw [h3] at h1
      nlinarith only [h1, h2]
    rw [htrig]
    have htx_le : t * x / 2 ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left hxpi ht0.le
      rw [mul_div_cancel₀ _ ht0.ne'] at this
      linarith
    have hj := jordan_sin (θ := t * x / 2) (by positivity) htx_le
    have hj2 : ((2 / Real.pi) * (t * x / 2)) ^ 2 ≤ Real.sin (t * x / 2) ^ 2 := by
      have hnn : 0 ≤ (2 / Real.pi) * (t * x / 2) := by positivity
      nlinarith only [hj, hnn]
    have heq : 2 * ((2 / Real.pi) * (t * x / 2)) ^ 2 / t ^ 2 = (2 / Real.pi ^ 2) * x ^ 2 := by
      field_simp [ht0.ne', Real.pi_ne_zero]
    rw [← heq]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  rw [H2_eq]
  have hAt_quad : (11 / (15 * Real.pi ^ 2)) * x ^ 2 ≤ At t x := by
    have hg1 := gP_ge_one hx0 hx1
    have hprod : (2 / Real.pi ^ 2) * x ^ 2 * (11 / 30) ≤ Ct x * gP x :=
      mul_le_mul hCt_jor hg1 (by norm_num) hCt_x_nn
    have heq : (2 / Real.pi ^ 2) * x ^ 2 * (11 / 30) = (11 / (15 * Real.pi ^ 2)) * x ^ 2 := by
      ring
    linarith
  have hcB_ub : c0 t * Bfun x ≤ (8 * (1 + t ^ 2) / t ^ 6) * (8 / 15 * x ^ 2) :=
    mul_le_mul (c0_le_cs ht0.ne') (Bfun_le_quad hx0 hx2)
      (Bfun_nonneg hx0 hx2) (by positivity)
  have hcoeff : (8 * (1 + t ^ 2) / t ^ 6) * (8 / 15 : ℝ) ≤
      (8 / 9 : ℝ) * (11 / (15 * Real.pi ^ 2)) := by
    have hLHS : (8 * (1 + t ^ 2) / t ^ 6) * (8 / 15 : ℝ) ≤ (3 / 100 : ℝ) := by
      have ht2 : (19 / 5 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith only [ht]
      have ht4 : (19 / 5 : ℝ) ^ 4 ≤ t ^ 4 := by nlinarith only [ht2]
      have ht6 : (19 / 5 : ℝ) ^ 6 ≤ t ^ 6 := by
        have := mul_le_mul ht4 ht2 (by positivity) (by positivity)
        linarith
      have hpow : t ^ 2 * (19 / 5 : ℝ) ^ 4 ≤ t ^ 6 := by
        have := mul_le_mul_of_nonneg_left ht4 (sq_nonneg t)
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < t ^ 6)]
      nlinarith only [ht6, hpow]
    have hRHS : (6 / 100 : ℝ) ≤ (8 / 9 : ℝ) * (11 / (15 * Real.pi ^ 2)) := by
      have hpi2 : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := by nlinarith only [Real.pi_pos, hpi_lt]
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 15 * Real.pi ^ 2)]
      nlinarith only [hpi2]
    linarith
  have hmul : (8 * (1 + t ^ 2) / t ^ 6) * (8 / 15 * x ^ 2) ≤
      (8 / 9 : ℝ) * ((11 / (15 * Real.pi ^ 2)) * x ^ 2) := by
    have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
    linarith
  linarith

private lemma bernstein_q1_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxhi : x ≤ 5 / 6) :
    0 ≤ ((16 / 15 : ℝ) ^ 2 - gP x ^ 2) / (2 * (16 / 15 : ℝ)) +
        (4 * x + 8 * ((16 / 15 : ℝ) - gP x) / (16 / 15 : ℝ) - 15 / 2 - 9 * Bfun x) *
          (x ^ 2 / (314 / 100 : ℝ) ^ 2) +
        (4 * x - 30 - 9 * Bfun x) * (x ^ 2 / (314 / 100 : ℝ) ^ 2) ^ 2 := by
  have heq :
      ((16 / 15 : ℝ) ^ 2 - gP x ^ 2) / (2 * (16 / 15 : ℝ)) +
        (4 * x + 8 * ((16 / 15 : ℝ) - gP x) / (16 / 15 : ℝ) - 15 / 2 - 9 * Bfun x) *
          (x ^ 2 / (314 / 100 : ℝ) ^ 2) +
        (4 * x - 30 - 9 * Bfun x) * (x ^ 2 / (314 / 100 : ℝ) ^ 2) ^ 2 =
      x ^ 2 * (
        (142250038272 / 48142578125 : ℝ) * ((5 / 6 : ℝ) - x) ^ 9 +
        (1226228295168 / 48142578125 : ℝ) * x * ((5 / 6 : ℝ) - x) ^ 8 +
        (112961826412141248 / 1186666408203125 : ℝ) * x ^ 2 * ((5 / 6 : ℝ) - x) ^ 7 +
        (240375136082222592 / 1186666408203125 : ℝ) * x ^ 3 * ((5 / 6 : ℝ) - x) ^ 6 +
        (320411378823552108 / 1186666408203125 : ℝ) * x ^ 4 * ((5 / 6 : ℝ) - x) ^ 5 +
        (276004153807906878 / 1186666408203125 : ℝ) * x ^ 5 * ((5 / 6 : ℝ) - x) ^ 4 +
        (303782655157798689 / 2373332816406250 : ℝ) * x ^ 6 * ((5 / 6 : ℝ) - x) ^ 3 +
        (703489557251882997 / 16613329714843750 : ℝ) * x ^ 7 * ((5 / 6 : ℝ) - x) ^ 2 +
        (3829080970767610741 / 531626550875000000 : ℝ) * x ^ 8 * ((5 / 6 : ℝ) - x) +
        (207939967072064309 / 531626550875000000 : ℝ) * x ^ 9) := by
    rw [gP_expanded, Bfun_closed]; ring
  rw [heq]
  have h1 : 0 ≤ (5 / 6 : ℝ) - x := by linarith
  positivity

private lemma bernstein_q2_nonneg {x : ℝ} (hxlo : 4 / 5 ≤ x) (hx2 : x ≤ 2) :
    0 ≤ ((16 / 15 : ℝ) ^ 2 - gP x ^ 2) / (2 * (16 / 15 : ℝ)) +
        (4 * x + 8 * ((16 / 15 : ℝ) - gP x) / (16 / 15 : ℝ) - 15 / 2 - 9 * Bfun x) *
          (25 / 361 : ℝ) +
        (4 * x - 30 - 9 * Bfun x) * (25 / 361 : ℝ) ^ 2 := by
  have heq :
      ((16 / 15 : ℝ) ^ 2 - gP x ^ 2) / (2 * (16 / 15 : ℝ)) +
        (4 * x + 8 * ((16 / 15 : ℝ) - gP x) / (16 / 15 : ℝ) - 15 / 2 - 9 * Bfun x) *
          (25 / 361 : ℝ) +
        (4 * x - 30 - 9 * Bfun x) * (25 / 361 : ℝ) ^ 2 =
      (9546191256277 / 1654802629724160 : ℝ) * ((2 : ℝ) - x) ^ 10 +
      (34660957841605 / 165480262972416 : ℝ) * (x - (4 / 5 : ℝ)) * ((2 : ℝ) - x) ^ 9 +
      (53976282206725 / 36773391771648 : ℝ) * (x - (4 / 5 : ℝ)) ^ 2 * ((2 : ℝ) - x) ^ 8 +
      (66409798819375 / 13790021914368 : ℝ) * (x - (4 / 5 : ℝ)) ^ 3 * ((2 : ℝ) - x) ^ 7 +
      (72249439403125 / 7880012522496 : ℝ) * (x - (4 / 5 : ℝ)) ^ 4 * ((2 : ℝ) - x) ^ 6 +
      (14558483140625 / 1313335420416 : ℝ) * (x - (4 / 5 : ℝ)) ^ 5 * ((2 : ℝ) - x) ^ 5 +
      (69565533203125 / 7880012522496 : ℝ) * (x - (4 / 5 : ℝ)) ^ 6 * ((2 : ℝ) - x) ^ 4 +
      (63607216796875 / 13790021914368 : ℝ) * (x - (4 / 5 : ℝ)) ^ 7 * ((2 : ℝ) - x) ^ 3 +
      (55440595703125 / 36773391771648 : ℝ) * (x - (4 / 5 : ℝ)) ^ 8 * ((2 : ℝ) - x) ^ 2 +
      (45941376953125 / 165480262972416 : ℝ) * (x - (4 / 5 : ℝ)) ^ 9 * ((2 : ℝ) - x) +
      (7288431640625 / 330960525944832 : ℝ) * (x - (4 / 5 : ℝ)) ^ 10 := by
    rw [gP_expanded, Bfun_closed]; ring
  rw [heq]
  have h1 : 0 ≤ x - (4 / 5 : ℝ) := by linarith
  have h2 : 0 ≤ (2 : ℝ) - x := by linarith
  positivity

lemma H2_nonneg_regime2b {t x : ℝ} (ht : 19 / 5 ≤ t) (hxpi : Real.pi / t ≤ x) (hx2 : x ≤ 2) :
    0 ≤ H2 t x := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hxpi
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have htx_ge : (314 / 100 : ℝ) ≤ t * x := by
    have := mul_le_mul_of_nonneg_left hxpi ht0.le
    rw [mul_div_cancel₀ _ ht0.ne'] at this
    linarith
  rw [H2_eq, At_closed ht0.ne']
  suffices hgoal : 9 * (1 + t ^ 2) / t ^ 6 * Bfun x ≤ Aclosed t x by
    have h1 : c0 t * Bfun x ≤ 8 * (1 + t ^ 2) / t ^ 6 * Bfun x :=
      mul_le_mul_of_nonneg_right (c0_le_cs ht0.ne') (Bfun_nonneg hx0 hx2)
    have h2 : 8 * (1 + t ^ 2) / t ^ 6 * Bfun x =
        (8 / 9 : ℝ) * (9 * (1 + t ^ 2) / t ^ 6 * Bfun x) := by ring
    linarith
  let u0 : ℝ := 16 / (15 * t ^ 2) + (4 * x + 8) / t ^ 4 + 4 * x / t ^ 6
  let c : ℝ := -gP x / t ^ 2 + 3 * gP2 x / t ^ 4 - 5 * gP4 x / t ^ 6
  let s : ℝ := 2 * gP1 x / t ^ 3 - 4 * gP3 x / t ^ 5 + 6 * gP5 x / t ^ 7
  let C : ℝ := gP x / t ^ 2 + 8 / t ^ 4
  let S : ℝ := 4 / t ^ 3
  let M : ℝ := 16 / (15 * t ^ 2)
  have hM_pos : 0 < M := by positivity
  have hc_ge : -C ≤ c := by
    have hnum : 0 ≤ (12 * x - 2 * x ^ 3) / t ^ 4 + 20 * x / t ^ 6 := by
      have h1 : 0 ≤ 2 * x * (6 - x ^ 2) := by
        have hx2_le : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
        nlinarith only [hx0, hx2_le]
      have h2 : 12 * x - 2 * x ^ 3 = 2 * x * (6 - x ^ 2) := by ring
      rw [h2]; positivity
    have heq : c - (-C) = (12 * x - 2 * x ^ 3) / t ^ 4 + 20 * x / t ^ 6 := by
      dsimp only [c, C, gP2, gP4]; ring
    linarith
  have hc_le : c ≤ C := by
    have hg := gP_nonneg hx0 hx2
    have h1 : 20 * x / t ^ 6 ≤ (3 / 2 : ℝ) * x / t ^ 4 := by
      have ht2 : (19 / 5 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith only [ht]
      have heq : (3 / 2 : ℝ) * x / t ^ 4 - 20 * x / t ^ 6 =
          x * (3 / 2 * t ^ 2 - 20) / t ^ 6 := by
        field_simp [ht0.ne']
      have hnn : 0 ≤ x * (3 / 2 * t ^ 2 - 20) / t ^ 6 := by
        have : 0 ≤ 3 / 2 * t ^ 2 - 20 := by linarith
        positivity
      linarith
    have hpoly : 0 ≤ 16 - (27 / 2 : ℝ) * x + 2 * x ^ 3 := by
      have h2 : 16 - (27 / 2 : ℝ) * x + 2 * x ^ 3 =
          2 * (x - 3 / 2) ^ 2 * (x + 3) + 5 / 2 := by ring
      rw [h2]; positivity
    have hdiv : 0 ≤ (16 - (27 / 2 : ℝ) * x + 2 * x ^ 3) / t ^ 4 := by positivity
    have h2g : 0 ≤ 2 * gP x / t ^ 2 := by positivity
    have heq : C - c = 2 * gP x / t ^ 2 + (16 - (27 / 2 : ℝ) * x + 2 * x ^ 3) / t ^ 4 +
        ((3 / 2 : ℝ) * x / t ^ 4 - 20 * x / t ^ 6) := by
      dsimp only [c, C, gP2, gP4]; ring
    linarith
  have hc_sq : c ^ 2 ≤ C ^ 2 := by nlinarith only [hc_ge, hc_le]
  have hs_abs : |s| ≤ S := by
    dsimp only [s, S]
    have h1 : |2 * gP1 x| ≤ 64 / 27 := by
      rw [abs_le]
      have hnp := gP1_nonpos hx0
      have hlb : -(32 / 27 : ℝ) ≤ gP1 x := by
        unfold gP1
        have hfac : -80 * x + 60 * x ^ 2 - 5 * x ^ 4 =
            -5 * (x * (2 - x) ^ 2) * (4 + x) := by ring
        have hcub : x * (2 - x) ^ 2 ≤ 32 / 27 := by
          have hid : (32 / 27 : ℝ) - x * (2 - x) ^ 2 =
              (3 * x - 2) ^ 2 * (8 - 3 * x) / 27 := by ring
          have h8 : 0 ≤ 8 - 3 * x := by linarith
          have hnn : 0 ≤ (3 * x - 2) ^ 2 * (8 - 3 * x) / 27 := by positivity
          linarith
        have hmul : x * (2 - x) ^ 2 * (4 + x) ≤ (32 / 27 : ℝ) * 6 :=
          mul_le_mul hcub (by linarith) (by linarith) (by norm_num)
        linarith
      constructor <;> linarith
    have h2 : |4 * gP3 x| ≤ 16 := by
      unfold gP3
      rw [abs_le]
      have hx2_le : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
      have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
      constructor <;> linarith
    have h3 : |6 * gP5 x| = 24 := by unfold gP5; norm_num
    have htri : |2 * gP1 x / t ^ 3 - 4 * gP3 x / t ^ 5 + 6 * gP5 x / t ^ 7| ≤
        |2 * gP1 x| / t ^ 3 + |4 * gP3 x| / t ^ 5 + |6 * gP5 x| / t ^ 7 := by
      have ha := abs_add_le (2 * gP1 x / t ^ 3 - 4 * gP3 x / t ^ 5) (6 * gP5 x / t ^ 7)
      have hb := abs_sub (2 * gP1 x / t ^ 3) (4 * gP3 x / t ^ 5)
      rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 7)] at ha
      rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < t ^ 3),
        abs_of_pos (by positivity : 0 < t ^ 5)] at hb
      linarith
    have hsum_le : (64 / 27 : ℝ) / t ^ 3 + 16 / t ^ 5 + 24 / t ^ 7 ≤ 4 / t ^ 3 := by
      have ht2 : (19 / 5 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith only [ht]
      have heq : 4 / t ^ 3 - ((64 / 27 : ℝ) / t ^ 3 + 16 / t ^ 5 + 24 / t ^ 7) =
          ((44 / 27 : ℝ) * t ^ 4 - 16 * t ^ 2 - 24) / t ^ 7 := by
        field_simp [ht0.ne']; ring
      have hnn : 0 ≤ ((44 / 27 : ℝ) * t ^ 4 - 16 * t ^ 2 - 24) / t ^ 7 := by
        have hnum : 0 ≤ (44 / 27 : ℝ) * t ^ 4 - 16 * t ^ 2 - 24 := by
          have hid : (44 / 27 : ℝ) * t ^ 4 - 16 * t ^ 2 - 24 =
              (44 / 27 : ℝ) * (t ^ 2 - 54 / 11) ^ 2 - 696 / 11 := by ring
          have hsub : (19 / 5 : ℝ) ^ 2 - 54 / 11 ≤ t ^ 2 - 54 / 11 := by linarith
          nlinarith only [hid, hsub]
        positivity
      linarith
    have hd1 : |2 * gP1 x| / t ^ 3 ≤ (64 / 27 : ℝ) / t ^ 3 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hd2 : |4 * gP3 x| / t ^ 5 ≤ 16 / t ^ 5 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    rw [h3] at htri
    linarith
  have hs_sq : s ^ 2 ≤ S ^ 2 := by
    have h := abs_le.mp hs_abs
    nlinarith only [h.1, h.2]
  have htrig_lb : -((C ^ 2 + S ^ 2 + M ^ 2) / (2 * M)) ≤
      c * Real.cos (t * x) + s * Real.sin (t * x) := by
    have hsq1 := sq_nonneg (M * Real.cos (t * x) + c)
    have hsq2 := sq_nonneg (M * Real.sin (t * x) + s)
    have hsc := Real.sin_sq_add_cos_sq (t * x)
    have hlin : -(C ^ 2 + S ^ 2 + M ^ 2) ≤
        2 * M * (c * Real.cos (t * x) + s * Real.sin (t * x)) := by
      nlinarith only [hsq1, hsq2, hsc, hc_sq, hs_sq]
    rw [← neg_div, div_le_iff₀ (by positivity : 0 < 2 * M)]
    linarith
  have hAclosed_eq : Aclosed t x = u0 + c * Real.cos (t * x) + s * Real.sin (t * x) := rfl
  rw [hAclosed_eq]
  suffices hquad : 0 ≤ t ^ 2 * (u0 - 9 * (1 + t ^ 2) / t ^ 6 * Bfun x -
      (C ^ 2 + S ^ 2 + M ^ 2) / (2 * M)) by
    have hnn : 0 ≤ u0 - 9 * (1 + t ^ 2) / t ^ 6 * Bfun x -
        (C ^ 2 + S ^ 2 + M ^ 2) / (2 * M) :=
      nonneg_of_mul_nonneg_right hquad (by positivity)
    linarith
  let m : ℝ := 16 / 15
  let Ax : ℝ := (m ^ 2 - gP x ^ 2) / (2 * m)
  let Ex : ℝ := 4 * x + 8 * (m - gP x) / m - 15 / 2 - 9 * Bfun x
  let Gx : ℝ := 4 * x - 30 - 9 * Bfun x
  let st : ℝ := 1 / t ^ 2
  have hrewrite :
      t ^ 2 * (u0 - 9 * (1 + t ^ 2) / t ^ 6 * Bfun x - (C ^ 2 + S ^ 2 + M ^ 2) / (2 * M)) =
        Ax + Ex * st + Gx * st ^ 2 := by
    dsimp only [u0, C, S, M, m, Ax, Ex, Gx, st]
    field_simp [ht0.ne']
    ring
  rw [hrewrite]
  have hAx_nn : 0 ≤ Ax := by
    dsimp only [Ax, m]
    have h1 := gP_nonneg hx0 hx2
    have h2 := gP_le_m hx0 hx2
    have hnum : 0 ≤ (16 / 15 : ℝ) ^ 2 - gP x ^ 2 := by
      have : (16 / 15 : ℝ) ^ 2 - gP x ^ 2 = (16 / 15 - gP x) * (16 / 15 + gP x) := by ring
      rw [this]; exact mul_nonneg (by linarith) (by linarith)
    exact div_nonneg hnum (by norm_num)
  have hGx_np : Gx ≤ 0 := by
    dsimp only [Gx]
    have hB := Bfun_nonneg hx0 hx2
    linarith
  have hst_pos : 0 < st := by positivity
  have hconcave : ∀ s2 : ℝ, 0 < s2 → st ≤ s2 → 0 ≤ Ax + Ex * s2 + Gx * s2 ^ 2 →
      0 ≤ Ax + Ex * st + Gx * st ^ 2 := by
    intro s2 hs2_pos hst_le hq2
    have hid : Ax + Ex * st + Gx * st ^ 2 =
        (1 - st / s2) * Ax + (st / s2) * (Ax + Ex * s2 + Gx * s2 ^ 2) +
          (-Gx) * st * (s2 - st) := by
      field_simp [hs2_pos.ne']; ring
    rw [hid]
    have h1 : 0 ≤ 1 - st / s2 := by
      rw [sub_nonneg, div_le_one hs2_pos]; exact hst_le
    have h2 : 0 ≤ st / s2 := by positivity
    have h3 : 0 ≤ -Gx := by linarith
    have h4 : 0 ≤ s2 - st := by linarith
    positivity
  by_cases hx_split : x ≤ 5 / 6
  · have hx_pos : 0 < x := by
      have : (0 : ℝ) < Real.pi / t := by positivity
      linarith
    let s2 : ℝ := x ^ 2 / (314 / 100 : ℝ) ^ 2
    have hs2_pos : 0 < s2 := by positivity
    have hst_le : st ≤ s2 := by
      dsimp only [st, s2]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [htx_ge]
    exact hconcave s2 hs2_pos hst_le (bernstein_q1_nonneg hx0 hx_split)
  · have hx_lo : (4 / 5 : ℝ) ≤ x := by linarith
    let s2 : ℝ := 25 / 361
    have hs2_pos : 0 < s2 := by norm_num
    have hst_le : st ≤ s2 := by
      dsimp only [st, s2]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [ht]
    exact hconcave s2 hs2_pos hst_le (bernstein_q2_nonneg hx_lo hx2)

lemma H2_nonneg_all {t x : ℝ} (ht1 : Real.pi / 2 < t) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    0 ≤ H2 t x := by
  by_cases ht_reg : t ≤ 19 / 5
  · exact H2_nonneg_regime1 ht1 ht_reg hx0 hx2
  · have ht_ge : 19 / 5 ≤ t := le_of_not_ge ht_reg
    by_cases hx_pi : x ≤ Real.pi / t
    · exact H2_nonneg_regime2a ht_ge hx0 hx_pi
    · exact H2_nonneg_regime2b ht_ge (le_of_not_ge hx_pi) hx2

end

end PintzLeafAux

theorem solution (a t : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 13)
    (ht1 : Real.pi / 2 < |t|) (ht8 : |t| < 8) :
    (Gc (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR 0 ≤
      (Gc ((a : ℂ) + (t : ℂ) * Complex.I)).re / GR a := by
  have _ := ha
  have _ := ht8
  let s : ℝ := |t|
  have hcos_eq : ∀ u : ℝ, Real.cos (t * u) = Real.cos (s * u) := fun u => by
    dsimp only [s]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
  have hGc0 : (Gc (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = PintzLeafAux.c0 s := by
    rw [PintzLeafAux.Gc_re_eq]
    unfold PintzLeafAux.c0
    congr 1; ext u
    simp [hcos_eq u]
  have hGca : (Gc ((a : ℂ) + (t : ℂ) * Complex.I)).re =
      ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.cos (s * u) * gP u := by
    rw [PintzLeafAux.Gc_re_eq]
    congr 1; ext u
    rw [hcos_eq u]
  rw [hGc0, hGca, PintzLeafAux.GR_zero]
  have hGRa_pos : 0 < GR a := PintzLeafAux.GR_pos a
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8 / 9) hGRa_pos]
  have hdiff :
      (8 / 9 : ℝ) * (∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.cos (s * u) * gP u) -
        PintzLeafAux.c0 s * GR a =
        a * Real.exp (-a * 2) * PintzLeafAux.H2 s 2 +
          a ^ 2 * ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * PintzLeafAux.H2 s u :=
    PintzLeafAux.double_ibp a s
  have hH2_nn : ∀ u ∈ Set.Icc (0 : ℝ) 2, 0 ≤ PintzLeafAux.H2 s u := fun u hu =>
    PintzLeafAux.H2_nonneg_all ht1 hu.1 hu.2
  have hterm1 : 0 ≤ a * Real.exp (-a * 2) * PintzLeafAux.H2 s 2 :=
    mul_nonneg (mul_nonneg ha0 (Real.exp_pos _).le) (hH2_nn 2 ⟨by norm_num, le_rfl⟩)
  have hterm2 : 0 ≤ a ^ 2 * ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * PintzLeafAux.H2 s u :=
    mul_nonneg (sq_nonneg a)
      (intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
        mul_nonneg (Real.exp_pos _).le (hH2_nn u hu))
  linarith
