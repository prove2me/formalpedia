-- Prove2me | solution 1 for AgainstProb.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:03:26.084902+00:00
-- url     : https://prove2.me/submissions/c113b38e-6973-4e79-8189-f397e69358c0

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology MeasureTheory Real
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace JLAux

/-- The sign `±1` of a Boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num

lemma sum_exp_linear (d : ℕ) (x : Fin d → ℝ) (s : ℝ) :
    ∑ a : Fin d → Bool, Real.exp (s * ∑ i, sg (a i) * x i) =
      ∏ i, (Real.exp (s * x i) + Real.exp (-(s * x i))) := by
  have h1 : ∀ a : Fin d → Bool, Real.exp (s * ∑ i, sg (a i) * x i) =
      ∏ i, Real.exp (s * (sg (a i) * x i)) := by
    intro a; rw [Finset.mul_sum, Real.exp_sum]
  simp only [h1]
  have h2 : ∏ i, (Real.exp (s * x i) + Real.exp (-(s * x i))) =
      ∏ i, ∑ b : Bool, Real.exp (s * (sg b * x i)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [sg, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, mul_neg]
  rw [h2, Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma avg_exp_linear_le (d : ℕ) (x : Fin d → ℝ) (s : ℝ) :
    (∑ a : Fin d → Bool, Real.exp (s * ∑ i, sg (a i) * x i)) / 2 ^ d ≤
      Real.exp (s ^ 2 * (∑ i, x i ^ 2) / 2) := by
  rw [sum_exp_linear, div_le_iff₀ (by positivity)]
  have h : ∀ i, Real.exp (s * x i) + Real.exp (-(s * x i)) ≤ 2 * Real.exp ((s * x i) ^ 2 / 2) := by
    intro i
    have := Real.cosh_le_exp_half_sq (s * x i)
    rw [Real.cosh_eq] at this
    linarith
  calc ∏ i, (Real.exp (s * x i) + Real.exp (-(s * x i)))
      ≤ ∏ i, (2 * Real.exp ((s * x i) ^ 2 / 2)) :=
        Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => h i)
    _ = Real.exp (s ^ 2 * (∑ i, x i ^ 2) / 2) * 2 ^ d := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, mul_comm]
        congr 2
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring

lemma integrable_exp_quad (c : ℝ) :
    Integrable (fun g : ℝ => Real.exp (-(1 / 2) * g ^ 2 + c * g)) := by
  have h1 : (fun g : ℝ => Real.exp (-(1 / 2) * g ^ 2 + c * g)) =
      fun g => Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * (g - c) ^ 2) := by
    funext g; rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right c).const_mul _

lemma integral_exp_quad (c : ℝ) :
    ∫ g : ℝ, Real.exp (-(1 / 2) * g ^ 2 + c * g) = Real.sqrt (2 * π) * Real.exp (c ^ 2 / 2) := by
  have h1 : (fun g : ℝ => Real.exp (-(1 / 2) * g ^ 2 + c * g)) =
      fun g => Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * (g - c) ^ 2) := by
    funext g; rw [← Real.exp_add]; congr 1; ring
  rw [h1, integral_const_mul]
  rw [integral_sub_right_eq_self (fun g => Real.exp (-(1 / 2) * g ^ 2)) c]
  rw [integral_gaussian]
  have : π / (1 / 2) = 2 * π := by ring
  rw [this, mul_comm]

lemma avg_exp_sq_le (d : ℕ) (x : Fin d → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hμx : 2 * μ * (∑ i, x i ^ 2) < 1) :
    ((∑ a : Fin d → Bool, Real.exp (μ * (∑ i, sg (a i) * x i) ^ 2)) / 2 ^ d) ^ 2 ≤
      1 / (1 - 2 * μ * (∑ i, x i ^ 2)) := by
  set q := ∑ i, x i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set c := Real.sqrt (2 * μ) with hc
  have hc2 : c ^ 2 = 2 * μ := Real.sq_sqrt (by linarith)
  have hpi : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  -- Gaussian representation of each term
  have hrep : ∀ t : ℝ, Real.exp (μ * t ^ 2) =
      (∫ g : ℝ, Real.exp (-(1 / 2) * g ^ 2 + (c * t) * g)) / Real.sqrt (2 * π) := by
    intro t
    rw [integral_exp_quad, mul_div_cancel_left₀ _ hpi.ne']
    congr 1
    rw [mul_pow, hc2]; ring
  set S : (Fin d → Bool) → ℝ := fun a => ∑ i, sg (a i) * x i with hS
  have hsum : (∑ a : Fin d → Bool, Real.exp (μ * (S a) ^ 2)) / 2 ^ d =
      (∫ g : ℝ, (∑ a : Fin d → Bool, Real.exp (-(1 / 2) * g ^ 2 + (c * S a) * g)) / 2 ^ d) /
        Real.sqrt (2 * π) := by
    simp only [hrep]
    rw [integral_div, integral_finset_sum _ (fun a _ => integrable_exp_quad _),
      ← Finset.sum_div]
    ring
  have hpt : ∀ g : ℝ, (∑ a : Fin d → Bool, Real.exp (-(1 / 2) * g ^ 2 + (c * S a) * g)) / 2 ^ d ≤
      Real.exp (-(1 / 2 - μ * q) * g ^ 2) := by
    intro g
    have h := avg_exp_linear_le d x (c * g)
    have e : ∀ a, Real.exp (-(1 / 2) * g ^ 2 + (c * S a) * g) =
        Real.exp (-(1 / 2) * g ^ 2) * Real.exp ((c * g) * ∑ i, sg (a i) * x i) := by
      intro a; rw [← Real.exp_add]; congr 1; simp only [hS]; ring
    simp only [e]
    rw [← Finset.mul_sum, mul_div_assoc]
    calc Real.exp (-(1 / 2) * g ^ 2) *
          ((∑ a : Fin d → Bool, Real.exp ((c * g) * ∑ i, sg (a i) * x i)) / 2 ^ d)
        ≤ Real.exp (-(1 / 2) * g ^ 2) * Real.exp ((c * g) ^ 2 * q / 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = Real.exp (-(1 / 2 - μ * q) * g ^ 2) := by
          rw [← Real.exp_add]; congr 1; rw [mul_pow, hc2]; ring
  have hint1 : Integrable (fun g : ℝ =>
      (∑ a : Fin d → Bool, Real.exp (-(1 / 2) * g ^ 2 + (c * S a) * g)) / 2 ^ d) :=
    (integrable_finset_sum _ (fun a _ => integrable_exp_quad _)).div_const _
  have hb : 0 < 1 / 2 - μ * q := by linarith
  have hint2 : Integrable (fun g : ℝ => Real.exp (-(1 / 2 - μ * q) * g ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hle : (∑ a : Fin d → Bool, Real.exp (μ * (S a) ^ 2)) / 2 ^ d ≤
      Real.sqrt (π / (1 / 2 - μ * q)) / Real.sqrt (2 * π) := by
    rw [hsum, ← integral_gaussian]
    exact div_le_div_of_nonneg_right (integral_mono hint1 hint2 hpt) hpi.le
  have hnn : 0 ≤ (∑ a : Fin d → Bool, Real.exp (μ * (S a) ^ 2)) / 2 ^ d := by positivity
  calc ((∑ a : Fin d → Bool, Real.exp (μ * (S a) ^ 2)) / 2 ^ d) ^ 2
      ≤ (Real.sqrt (π / (1 / 2 - μ * q)) / Real.sqrt (2 * π)) ^ 2 :=
        pow_le_pow_left₀ hnn hle 2
    _ = 1 / (1 - 2 * μ * q) := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
        try ring

/-- `X_c(a) = |Σ_i ±c_i|²` for a complex vector `c`. -/
def Xc {d : ℕ} (c : Fin d → ℂ) (a : Fin d → Bool) : ℝ :=
  (∑ i, sg (a i) * (c i).re) ^ 2 + (∑ i, sg (a i) * (c i).im) ^ 2

lemma Xc_nonneg {d : ℕ} (c : Fin d → ℂ) (a : Fin d → Bool) : 0 ≤ Xc c a := by
  unfold Xc; positivity

/-- `‖c‖² = Σ |c_i|²`. -/
def nsq {d : ℕ} (c : Fin d → ℂ) : ℝ := ∑ i, ((c i).re ^ 2 + (c i).im ^ 2)

lemma nsq_nonneg {d : ℕ} (c : Fin d → ℂ) : 0 ≤ nsq c := by
  unfold nsq; positivity

lemma mgf_complex {d : ℕ} (c : Fin d → ℂ) (lam : ℝ) (hl : 0 ≤ lam)
    (hlq : 2 * lam * nsq c < 1) :
    (∑ a : Fin d → Bool, Real.exp (lam * Xc c a)) / 2 ^ d ≤
      Real.sqrt (1 / (1 - 2 * lam * nsq c)) := by
  set u : Fin d → ℝ := fun i => (c i).re
  set v : Fin d → ℝ := fun i => (c i).im
  set α := ∑ i, u i ^ 2 with hα
  set β := ∑ i, v i ^ 2 with hβ
  have hq : nsq c = α + β := by
    simp only [nsq, hα, hβ, Finset.sum_add_distrib]
    rfl
  have hα0 : 0 ≤ α := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hβ0 : 0 ≤ β := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set B := Real.sqrt (1 / (1 - 2 * lam * nsq c)) with hB
  have hden : 0 < 1 - 2 * lam * nsq c := by linarith
  have hB1 : 1 ≤ B := by
    rw [hB, Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ hden]
    nlinarith [nsq_nonneg c]
  -- a single real square
  have hsq : ∀ (w : Fin d → ℝ) (μ : ℝ), 0 ≤ μ → μ * (∑ i, w i ^ 2) = lam * nsq c →
      (∑ a : Fin d → Bool, Real.exp (μ * (∑ i, sg (a i) * w i) ^ 2)) / 2 ^ d ≤ B := by
    intro w μ hμ hμw
    have h := avg_exp_sq_le d w μ hμ (by rw [mul_assoc, hμw, ← mul_assoc]; exact hlq)
    rw [mul_assoc, hμw, ← mul_assoc] at h
    have hnn : 0 ≤ (∑ a : Fin d → Bool, Real.exp (μ * (∑ i, sg (a i) * w i) ^ 2)) / 2 ^ d := by
      positivity
    rw [hB]
    exact Real.le_sqrt_of_sq_le h
  by_cases ha : α = 0
  · have hu : ∀ i, u i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 ha.symm.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have e : ∀ a, lam * Xc c a = lam * (∑ i, sg (a i) * v i) ^ 2 := by
      intro a; simp only [Xc]; rw [show (∑ i, sg (a i) * (c i).re) = 0 from by
        apply Finset.sum_eq_zero; intro i _; rw [show (c i).re = u i from rfl, hu i, mul_zero]]
      ring
    simp only [e]
    exact hsq v lam hl (by rw [hq, ha, zero_add])
  by_cases hb : β = 0
  · have hv : ∀ i, v i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).1 hb i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have e : ∀ a, lam * Xc c a = lam * (∑ i, sg (a i) * u i) ^ 2 := by
      intro a; simp only [Xc]; rw [show (∑ i, sg (a i) * (c i).im) = 0 from by
        apply Finset.sum_eq_zero; intro i _; rw [show (c i).im = v i from rfl, hv i, mul_zero]]
      ring
    simp only [e]
    exact hsq u lam hl (by rw [hq, hb, add_zero])
  have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm ha)
  have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hb)
  set q := α + β with hqdef
  have hqp : 0 < q := by linarith
  -- convexity of `exp`
  have hconv : ∀ a, Real.exp (lam * Xc c a) ≤
      (α / q) * Real.exp ((lam * q / α) * (∑ i, sg (a i) * u i) ^ 2) +
        (β / q) * Real.exp ((lam * q / β) * (∑ i, sg (a i) * v i) ^ 2) := by
    intro a
    have h := convexOn_exp.2 (Set.mem_univ ((lam * q / α) * (∑ i, sg (a i) * u i) ^ 2))
      (Set.mem_univ ((lam * q / β) * (∑ i, sg (a i) * v i) ^ 2))
      (div_nonneg hα0 hqp.le) (div_nonneg hβ0 hqp.le)
      (by rw [← add_div]; exact div_self hqp.ne')
    simp only [smul_eq_mul] at h
    have harg : lam * Xc c a = (α / q) * ((lam * q / α) * (∑ i, sg (a i) * u i) ^ 2) +
        (β / q) * ((lam * q / β) * (∑ i, sg (a i) * v i) ^ 2) := by
      simp only [Xc]
      field_simp
      ring
    rw [harg]
    exact h
  have h1 := hsq u (lam * q / α) (by positivity) (by rw [hq, ← hα]; field_simp)
  have h2 := hsq v (lam * q / β) (by positivity) (by rw [hq, ← hβ]; field_simp)
  calc (∑ a : Fin d → Bool, Real.exp (lam * Xc c a)) / 2 ^ d
      ≤ (∑ a : Fin d → Bool, ((α / q) * Real.exp ((lam * q / α) * (∑ i, sg (a i) * u i) ^ 2) +
          (β / q) * Real.exp ((lam * q / β) * (∑ i, sg (a i) * v i) ^ 2))) / 2 ^ d :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hconv a)) (by positivity)
    _ = (α / q) * ((∑ a : Fin d → Bool, Real.exp ((lam * q / α) * (∑ i, sg (a i) * u i) ^ 2)) / 2 ^ d)
        + (β / q) * ((∑ a : Fin d → Bool,
            Real.exp ((lam * q / β) * (∑ i, sg (a i) * v i) ^ 2)) / 2 ^ d) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ (α / q) * B + (β / q) * B := by gcongr
    _ = B := by field_simp; exact hqdef.symm

lemma sqrt_bound (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 8) :
    Real.sqrt (1 / (1 - 2 * y)) ≤ Real.exp (y + 3 * y ^ 2) := by
  have hpos : 0 < 1 - 2 * y := by linarith
  calc Real.sqrt (1 / (1 - 2 * y)) ≤ 1 + y + 3 * y ^ 2 := by
        rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hpos]
        nlinarith [sq_nonneg y, mul_nonneg h0 (sq_nonneg y), mul_nonneg (sq_nonneg y) (sq_nonneg y)]
    _ ≤ Real.exp (y + 3 * y ^ 2) := by
        have := Real.add_one_le_exp (y + 3 * y ^ 2); linarith

lemma exp_neg_le (z : ℝ) (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hz
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos z)]
  have hp : 0 < 1 - z + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
  calc (1 : ℝ) ≤ (1 + z + z ^ 2 / 2) * (1 - z + z ^ 2 / 2) := by nlinarith [sq_nonneg (z ^ 2)]
    _ ≤ Real.exp z * (1 - z + z ^ 2 / 2) := mul_le_mul_of_nonneg_right h hp.le
    _ = (1 - z + z ^ 2 / 2) * Real.exp z := mul_comm _ _

/-- Flip the `i`-th sign. -/
def flipAt {d : ℕ} (i : Fin d) (a : Fin d → Bool) : Fin d → Bool := Function.update a i (!a i)

lemma flipAt_invol {d : ℕ} (i : Fin d) : Function.Involutive (flipAt i) := by
  intro a; funext j
  by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

lemma sum_sg_mul (d : ℕ) (i j : Fin d) :
    ∑ a : Fin d → Bool, sg (a i) * sg (a j) = if i = j then (2 : ℝ) ^ d else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    simp only [← sq, sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · rw [if_neg hij]
    set f : (Fin d → Bool) → ℝ := fun a => sg (a i) * sg (a j)
    have hf : ∀ a, f (flipAt i a) = - f a := by
      intro a
      simp only [f, flipAt, Function.update_self, Function.update_of_ne (Ne.symm hij)]
      cases a i <;> cases a j <;> simp [sg]
    have hS : ∑ a, f a = ∑ a, f (flipAt i a) :=
      (Equiv.sum_comp (flipAt_invol i).toPerm f).symm
    simp only [hf, Finset.sum_neg_distrib] at hS
    linarith

lemma sum_sq_rad (d : ℕ) (w : Fin d → ℝ) :
    ∑ a : Fin d → Bool, (∑ i, sg (a i) * w i) ^ 2 = 2 ^ d * ∑ i, w i ^ 2 := by
  have e : ∀ a : Fin d → Bool, (∑ i, sg (a i) * w i) ^ 2 =
      ∑ i, ∑ j, (sg (a i) * sg (a j)) * (w i * w j) := by
    intro a; rw [sq, Finset.sum_mul_sum]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Bool))), ← Finset.sum_mul,
    sum_sg_mul]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma sum_Xc (d : ℕ) (c : Fin d → ℂ) : ∑ a : Fin d → Bool, Xc c a = 2 ^ d * nsq c := by
  simp only [Xc, Finset.sum_add_distrib, sum_sq_rad, nsq]
  ring

lemma second_moment {d : ℕ} (c : Fin d → ℂ) (hq : 0 < nsq c) :
    (∑ a : Fin d → Bool, Xc c a ^ 2) / 2 ^ d ≤ 150 * nsq c ^ 2 := by
  set q := nsq c
  set l0 := 1 / (8 * q) with hl0
  have hl0p : 0 < l0 := by positivity
  have hpt : ∀ a, Xc c a ^ 2 ≤ 128 * q ^ 2 * Real.exp (l0 * Xc c a) := by
    intro a
    have hz := Real.quadratic_le_exp_of_nonneg (mul_nonneg hl0p.le (Xc_nonneg c a))
    have h2 : (l0 * Xc c a) ^ 2 / 2 ≤ Real.exp (l0 * Xc c a) := by
      nlinarith [mul_nonneg hl0p.le (Xc_nonneg c a)]
    have e : Xc c a ^ 2 = 128 * q ^ 2 * ((l0 * Xc c a) ^ 2 / 2) := by
      rw [hl0]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hm := mgf_complex c l0 hl0p.le (by
    rw [hl0]; have : 0 < nsq c := hq; field_simp; linarith)
  have hs : Real.sqrt (1 / (1 - 2 * l0 * q)) ≤ 7 / 6 := by
    rw [Real.sqrt_le_left (by norm_num), hl0]
    field_simp
    norm_num
  calc (∑ a : Fin d → Bool, Xc c a ^ 2) / 2 ^ d
      ≤ (∑ a : Fin d → Bool, 128 * q ^ 2 * Real.exp (l0 * Xc c a)) / 2 ^ d :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hpt a)) (by positivity)
    _ = 128 * q ^ 2 * ((∑ a : Fin d → Bool, Real.exp (l0 * Xc c a)) / 2 ^ d) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 128 * q ^ 2 * (7 / 6) := by
        apply mul_le_mul_of_nonneg_left (hm.trans hs) (by positivity)
    _ ≤ 150 * q ^ 2 := by nlinarith [sq_nonneg q]

lemma mgf_neg {d : ℕ} (c : Fin d → ℂ) (hq : 0 < nsq c) (lam : ℝ) (hl : 0 ≤ lam) :
    (∑ a : Fin d → Bool, Real.exp (-(lam * Xc c a))) / 2 ^ d ≤
      Real.exp (-(lam * nsq c) + 75 * (lam * nsq c) ^ 2) := by
  have hpt : ∀ a, Real.exp (-(lam * Xc c a)) ≤
      1 - lam * Xc c a + lam ^ 2 * Xc c a ^ 2 / 2 := by
    intro a
    have := exp_neg_le (lam * Xc c a) (mul_nonneg hl (Xc_nonneg c a))
    nlinarith
  have h2 := second_moment c hq
  have hsum := sum_Xc d c
  calc (∑ a : Fin d → Bool, Real.exp (-(lam * Xc c a))) / 2 ^ d
      ≤ (∑ a : Fin d → Bool, (1 - lam * Xc c a + lam ^ 2 * Xc c a ^ 2 / 2)) / 2 ^ d :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hpt a)) (by positivity)
    _ = 1 - lam * ((∑ a : Fin d → Bool, Xc c a) / 2 ^ d) +
          lam ^ 2 / 2 * ((∑ a : Fin d → Bool, Xc c a ^ 2) / 2 ^ d) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum]
        rw [show ∑ x : Fin d → Bool, lam ^ 2 * Xc c x ^ 2 / 2 =
            lam ^ 2 / 2 * ∑ x : Fin d → Bool, Xc c x ^ 2 from by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring]
        rw [nsmul_eq_mul]
        push_cast
        field_simp
        try ring
    _ ≤ 1 - lam * nsq c + lam ^ 2 / 2 * (150 * nsq c ^ 2) := by
        rw [hsum, mul_div_cancel_left₀ _ (by positivity)]
        have : 0 ≤ lam ^ 2 / 2 := by positivity
        nlinarith
    _ ≤ Real.exp (-(lam * nsq c) + 75 * (lam * nsq c) ^ 2) := by
        have := Real.add_one_le_exp (-(lam * nsq c) + 75 * (lam * nsq c) ^ 2)
        nlinarith

lemma sum_prod_rows {k d : ℕ} (f : (Fin d → Bool) → ℝ) :
    ∑ A : Fin k → Fin d → Bool, ∏ r, f (A r) = (∑ a : Fin d → Bool, f a) ^ k := by
  rw [← Fin.prod_const, Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin d → Bool)))
    (fun _ a => f a), Fintype.piFinset_univ]

lemma card_markov {α : Type*} [Fintype α] (Φ : α → ℝ) (t lam : ℝ) (hl : 0 ≤ lam) :
    ((Finset.univ.filter (fun A => t ≤ Φ A)).card : ℝ) ≤ ∑ A, Real.exp (lam * (Φ A - t)) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  calc ∑ A ∈ Finset.univ.filter (fun A => t ≤ Φ A), ((1 : ℕ) : ℝ)
      ≤ ∑ A ∈ Finset.univ.filter (fun A => t ≤ Φ A), Real.exp (lam * (Φ A - t)) := by
        apply Finset.sum_le_sum
        intro A hA
        simp only [Finset.mem_filter] at hA
        push_cast
        exact Real.one_le_exp (mul_nonneg hl (by linarith [hA.2]))
    _ ≤ ∑ A, Real.exp (lam * (Φ A - t)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => (Real.exp_pos _).le)

lemma card_upper (k d : ℕ) (c : Fin d → ℂ) (hq : 0 < nsq c) (ε : ℝ) (h0 : 0 < ε)
    (h1 : ε ≤ 3 / 4) :
    ((Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
        (1 + ε) * k * nsq c ≤ ∑ r, Xc c (A r))).card : ℝ) ≤
      2 ^ (k * d) * Real.exp (-(k * ε ^ 2 / 12)) := by
  set q := nsq c with hqd
  set lam := ε / (6 * q) with hlam
  have hl : 0 ≤ lam := by positivity
  have hy : lam * q = ε / 6 := by rw [hlam]; field_simp
  refine (card_markov _ _ lam hl).trans ?_
  have e : ∀ A : Fin k → Fin d → Bool, Real.exp (lam * (∑ r, Xc c (A r) - (1 + ε) * k * q)) =
      Real.exp (-(lam * ((1 + ε) * k * q))) * ∏ r, Real.exp (lam * Xc c (A r)) := by
    intro A
    rw [← Real.exp_sum, ← Real.exp_add]; congr 1; rw [← Finset.mul_sum]; ring
  simp only [e]
  rw [← Finset.mul_sum, sum_prod_rows (k := k) (fun a => Real.exp (lam * Xc c a))]
  have hm := mgf_complex c lam hl (by rw [mul_assoc, hy]; linarith)
  rw [mul_assoc, hy] at hm
  have hm2 := hm.trans (sqrt_bound (ε / 6) (by positivity) (by linarith))
  have hm3 : ∑ a : Fin d → Bool, Real.exp (lam * Xc c a) ≤
      2 ^ d * Real.exp (ε / 6 + 3 * (ε / 6) ^ 2) := by
    rw [div_le_iff₀ (by positivity)] at hm2; linarith
  calc Real.exp (-(lam * ((1 + ε) * k * q))) * (∑ a : Fin d → Bool, Real.exp (lam * Xc c a)) ^ k
      ≤ Real.exp (-(lam * ((1 + ε) * k * q))) *
          (2 ^ d * Real.exp (ε / 6 + 3 * (ε / 6) ^ 2)) ^ k := by
        gcongr
    _ = 2 ^ (k * d) * Real.exp (-(k * ε ^ 2 / 12)) := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_comm d k]
        rw [show lam * ((1 + ε) * k * q) = (1 + ε) * k * (lam * q) by ring, hy]
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        congr 2
        ring

lemma card_lower (k d : ℕ) (c : Fin d → ℂ) (hq : 0 < nsq c) (ε : ℝ) (h0 : 0 < ε) :
    ((Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
        ∑ r, Xc c (A r) ≤ (1 - ε) * k * nsq c)).card : ℝ) ≤
      2 ^ (k * d) * Real.exp (-(k * ε ^ 2 / 300)) := by
  set q := nsq c with hqd
  set lam := ε / (150 * q) with hlam
  have hl : 0 ≤ lam := by positivity
  have hy : lam * q = ε / 150 := by rw [hlam]; field_simp
  have hcm := card_markov (fun A : Fin k → Fin d → Bool => -(∑ r, Xc c (A r)))
    (-((1 - ε) * k * q)) lam hl
  have hfilt : (Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
        ∑ r, Xc c (A r) ≤ (1 - ε) * k * q)) =
      Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
        -((1 - ε) * k * q) ≤ -(∑ r, Xc c (A r))) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_le_neg_iff]
  rw [hfilt]
  refine hcm.trans ?_
  have e : ∀ A : Fin k → Fin d → Bool,
      Real.exp (lam * (-(∑ r, Xc c (A r)) - -((1 - ε) * k * q))) =
      Real.exp (lam * ((1 - ε) * k * q)) * ∏ r, Real.exp (-(lam * Xc c (A r))) := by
    intro A
    rw [← Real.exp_sum, ← Real.exp_add]; congr 1; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  simp only [e]
  rw [← Finset.mul_sum, sum_prod_rows (k := k) (fun a => Real.exp (-(lam * Xc c a)))]
  have hm := mgf_neg c hq lam hl
  rw [hy] at hm
  have hm3 : ∑ a : Fin d → Bool, Real.exp (-(lam * Xc c a)) ≤
      2 ^ d * Real.exp (-(ε / 150) + 75 * (ε / 150) ^ 2) := by
    rw [div_le_iff₀ (by positivity)] at hm; linarith
  calc Real.exp (lam * ((1 - ε) * k * q)) * (∑ a : Fin d → Bool, Real.exp (-(lam * Xc c a))) ^ k
      ≤ Real.exp (lam * ((1 - ε) * k * q)) *
          (2 ^ d * Real.exp (-(ε / 150) + 75 * (ε / 150) ^ 2)) ^ k := by
        gcongr
    _ = 2 ^ (k * d) * Real.exp (-(k * ε ^ 2 / 300)) := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_comm d k]
        rw [show lam * ((1 - ε) * k * q) = (1 - ε) * k * (lam * q) by ring, hy]
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        congr 2
        ring

lemma Xc_of_nsq_zero {d : ℕ} (c : Fin d → ℂ) (h : nsq c = 0) (a : Fin d → Bool) : Xc c a = 0 := by
  have hc : ∀ i, (c i).re = 0 ∧ (c i).im = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h i (Finset.mem_univ i)
    constructor <;> nlinarith [sq_nonneg (c i).re, sq_nonneg (c i).im]
  simp [Xc, hc]

lemma jl_exists {ι : Type*} (k d : ℕ) (T : Finset ι) (c : ι → Fin d → ℂ) (ε : ℝ) (h0 : 0 < ε)
    (h1 : ε ≤ 3 / 4) (hT : (T.card : ℝ) * (2 * Real.exp (-(k * ε ^ 2 / 300))) < 1) :
    ∃ A : Fin k → Fin d → Bool, ∀ t ∈ T,
      |∑ r, Xc (c t) (A r) - k * nsq (c t)| ≤ ε * k * nsq (c t) := by
  classical
  set bad : ι → Finset (Fin k → Fin d → Bool) := fun t => Finset.univ.filter
    (fun A => ¬ |∑ r, Xc (c t) (A r) - k * nsq (c t)| ≤ ε * k * nsq (c t)) with hbad
  have hcard : ∀ t, ((bad t).card : ℝ) ≤ 2 ^ (k * d) * (2 * Real.exp (-(k * ε ^ 2 / 300))) := by
    intro t
    by_cases hq : nsq (c t) = 0
    · have : bad t = ∅ := by
        rw [hbad]; ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_not]
        simp [Xc_of_nsq_zero _ hq, hq]
      rw [this]; simp; positivity
    · have hq' : 0 < nsq (c t) := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm hq)
      have hsub : bad t ⊆ (Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
          (1 + ε) * k * nsq (c t) ≤ ∑ r, Xc (c t) (A r))) ∪
          (Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
          ∑ r, Xc (c t) (A r) ≤ (1 - ε) * k * nsq (c t))) := by
        intro A hA
        simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and, abs_le, not_and_or,
          not_le] at hA
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hA with h | h
        · right; linarith
        · left; linarith
      have hu := card_upper k d (c t) hq' ε h0 h1
      have hl := card_lower k d (c t) hq' ε h0
      have hexp : Real.exp (-(k * ε ^ 2 / 12)) ≤ Real.exp (-(k * ε ^ 2 / 300)) := by
        apply Real.exp_le_exp.2
        have : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
        linarith
      calc ((bad t).card : ℝ) ≤ ((Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
            (1 + ε) * k * nsq (c t) ≤ ∑ r, Xc (c t) (A r))) ∪
            (Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
            ∑ r, Xc (c t) (A r) ≤ (1 - ε) * k * nsq (c t)))).card := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
            (1 + ε) * k * nsq (c t) ≤ ∑ r, Xc (c t) (A r))).card : ℝ) +
            ((Finset.univ.filter (fun A : Fin k → Fin d → Bool =>
            ∑ r, Xc (c t) (A r) ≤ (1 - ε) * k * nsq (c t))).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
        _ ≤ 2 ^ (k * d) * Real.exp (-(k * ε ^ 2 / 12)) +
            2 ^ (k * d) * Real.exp (-(k * ε ^ 2 / 300)) := add_le_add hu hl
        _ ≤ 2 ^ (k * d) * (2 * Real.exp (-(k * ε ^ 2 / 300))) := by
            have : (0 : ℝ) ≤ 2 ^ (k * d) := by positivity
            nlinarith
  have hlt : (T.biUnion bad).card < (Finset.univ : Finset (Fin k → Fin d → Bool)).card := by
    have h1' : ((T.biUnion bad).card : ℝ) ≤ T.card * (2 ^ (k * d) *
        (2 * Real.exp (-(k * ε ^ 2 / 300)))) := by
      calc ((T.biUnion bad).card : ℝ) ≤ ∑ t ∈ T, ((bad t).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ t ∈ T, 2 ^ (k * d) * (2 * Real.exp (-(k * ε ^ 2 / 300))) :=
            Finset.sum_le_sum (fun t _ => hcard t)
        _ = T.card * (2 ^ (k * d) * (2 * Real.exp (-(k * ε ^ 2 / 300)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have huniv : ((Finset.univ : Finset (Fin k → Fin d → Bool)).card : ℝ) = 2 ^ (k * d) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin]
      push_cast; rw [← pow_mul, mul_comm]
    have : ((T.biUnion bad).card : ℝ) < ((Finset.univ : Finset (Fin k → Fin d → Bool)).card : ℝ) := by
      rw [huniv]
      have hp : (0 : ℝ) < 2 ^ (k * d) := by positivity
      calc ((T.biUnion bad).card : ℝ) ≤ T.card * (2 ^ (k * d) *
            (2 * Real.exp (-(k * ε ^ 2 / 300)))) := h1'
        _ = 2 ^ (k * d) * (T.card * (2 * Real.exp (-(k * ε ^ 2 / 300)))) := by ring
        _ < 2 ^ (k * d) * 1 := by gcongr
        _ = 2 ^ (k * d) := mul_one _
    exact_mod_cast this
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨A, fun t ht => ?_⟩
  by_contra hcon
  have hmem : A ∈ bad t := by
    simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcon
  exact hA (Finset.mem_biUnion.2 ⟨t, ht, hmem⟩)

end JLAux


namespace T6Aux

open AgainstProb ContinuousLinearMap InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section POVMBasics

lemma eff_isPos (N : POVM H) (F : Set N.Ω) : (N.eff F).IsPositive :=
  (nonneg_iff_isPositive _).1 (N.eff_nonneg F)

lemma eff_sa (N : POVM H) (F : Set N.Ω) : IsSelfAdjoint (N.eff F) :=
  (eff_isPos N F).isSelfAdjoint

lemma re_inner_eff_nonneg (N : POVM H) (F : Set N.Ω) (x : H) :
    0 ≤ RCLike.re ⟪x, N.eff F x⟫_ℂ :=
  (eff_isPos N F).re_inner_nonneg_right x

lemma re_inner_eff_union (N : POVM H) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) (x : H) :
    RCLike.re ⟪x, N.eff (F ∪ G) x⟫_ℂ =
      RCLike.re ⟪x, N.eff F x⟫_ℂ + RCLike.re ⟪x, N.eff G x⟫_ℂ := by
  obtain ⟨μ, hμ⟩ := N.sigma_additive x
  have h := measure_union hd hG (μ := μ)
  rw [hμ _ (hF.union hG), hμ _ hF, hμ _ hG] at h
  have h1 := re_inner_eff_nonneg N F x
  have h2 := re_inner_eff_nonneg N G x
  have h0 := re_inner_eff_nonneg N (F ∪ G) x
  rw [← ENNReal.ofReal_add h1 h2] at h
  exact (ENNReal.ofReal_eq_ofReal_iff h0 (add_nonneg h1 h2)).1 h

lemma re_inner_comm' (A : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪A x, x⟫_ℂ = RCLike.re ⟪x, A x⟫_ℂ := by
  have h := inner_conj_symm (𝕜 := ℂ) (A x) x
  rw [← h]
  simp only [RCLike.re_to_complex, Complex.conj_re]

lemma eq_of_re_inner_eq {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x, RCLike.re ⟪x, A x⟫_ℂ = RCLike.re ⟪x, B x⟫_ℂ) : A = B := by
  apply le_antisymm
  · rw [ContinuousLinearMap.le_def]
    refine ⟨(hB.sub hA).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, re_inner_comm', sub_apply, inner_sub_right, map_sub, h x]
    simp
  · rw [ContinuousLinearMap.le_def]
    refine ⟨(hA.sub hB).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, re_inner_comm', sub_apply, inner_sub_right, map_sub, h x]
    simp

lemma eff_union (N : POVM H) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) :
    N.eff (F ∪ G) = N.eff F + N.eff G := by
  apply eq_of_re_inner_eq (eff_sa N _) ((eff_sa N F).add (eff_sa N G))
  intro x
  rw [re_inner_eff_union N hF hG hd x, add_apply, inner_add_right, map_add]

lemma eff_empty (N : POVM H) : N.eff ∅ = 0 := by
  have h := eff_union N MeasurableSet.empty MeasurableSet.empty (Set.disjoint_empty ∅)
  rw [Set.empty_union] at h
  have : N.eff ∅ + N.eff ∅ = N.eff ∅ + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

lemma eff_finset_union (N : POVM H) {ι : Type*} (s : Finset ι) (F : ι → Set N.Ω)
    (hF : ∀ i ∈ s, MeasurableSet (F i)) (hd : (↑s : Set ι).PairwiseDisjoint F) :
    N.eff (⋃ i ∈ s, F i) = ∑ i ∈ s, N.eff (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eff_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hF' : ∀ i ∈ s, MeasurableSet (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hd' : (↑s : Set ι).PairwiseDisjoint F :=
      hd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [← ih hF' hd']
    apply eff_union N (hF a (Finset.mem_insert_self a s))
      (Finset.measurableSet_biUnion s (fun i hi => hF' i hi))
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

lemma eff_add_compl (N : POVM H) {F : Set N.Ω} (hF : MeasurableSet F) :
    N.eff F + N.eff Fᶜ = 1 := by
  rw [← eff_union N hF hF.compl disjoint_compl_right, Set.union_compl_self, N.eff_univ]

lemma re_inner_eff_le (N : POVM H) (F : Set N.Ω) (x : H) :
    RCLike.re ⟪x, N.eff F x⟫_ℂ ≤ ‖x‖ ^ 2 := by
  by_cases hF : MeasurableSet F
  · have h := eff_add_compl N hF
    have h2 := re_inner_eff_nonneg N Fᶜ x
    have h3 : RCLike.re ⟪x, N.eff F x⟫_ℂ + RCLike.re ⟪x, N.eff Fᶜ x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [← map_add, ← inner_add_right, ← ContinuousLinearMap.add_apply, h,
        ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      first
        | (rw [← RCLike.ofReal_pow, RCLike.ofReal_re])
        | (norm_cast)
        | simp
    linarith
  · rw [N.eff_nonmeas F hF]; simp

end POVMBasics

section TraceLemmas

lemma hilbertPositiveSqrt_eq' (A B : H →L[ℂ] H) (hB : B.IsPositive) (hBB : B.comp B = A) :
    hilbertPositiveSqrt A = B := by
  unfold hilbertPositiveSqrt
  have h2 : CFC.sqrt A = B :=
    CFC.sqrt_unique (by rw [mul_def, hBB]) ((nonneg_iff_isPositive B).2 hB)
  by_cases hA : A = 0
  · rw [if_pos hA]
    rw [hA, CFC.sqrt_zero] at h2
    exact h2
  · rw [if_neg hA]
    have hex : ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = A := ⟨B, hB, hBB⟩
    rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    have h1 : CFC.sqrt A = Classical.choose hex :=
      CFC.sqrt_unique (by rw [mul_def, hc.2]) ((nonneg_iff_isPositive _).2 hc.1)
    rw [← h1, h2]

lemma isPos_rankOne_self (v : H) : (rankOne ℂ v v).IsPositive := by
  refine ⟨?_, fun x => ?_⟩
  · have : IsSelfAdjoint (rankOne ℂ v v) := by
      rw [isSelfAdjoint_iff', adjoint_rankOne]
    exact this.isSymmetric
  · rw [reApplyInnerSelf_apply, rankOne_apply, inner_smul_left]
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    positivity

lemma hasSum_mul_rankOne (X : H →L[ℂ] H) (u w : H) :
    HasSum (fun i => basisDiagonal referenceBasis (X * rankOne ℂ u w) i) ⟪w, X u⟫_ℂ := by
  have h := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H).hasSum_inner_mul_inner w (X u)
  refine h.congr_fun ?_
  intro i
  simp only [basisDiagonal, ContinuousLinearMap.mul_apply, rankOne_apply, map_smul, inner_smul_right]

lemma hasSum_mul_finrank {ι : Type*} (X : H →L[ℂ] H) (s : Finset ι) (c : ι → ℂ)
    (u w : ι → H) :
    HasSum (fun i => basisDiagonal referenceBasis
        (X * ∑ p ∈ s, c p • rankOne ℂ (u p) (w p)) i)
      (∑ p ∈ s, c p * ⟪w p, X (u p)⟫_ℂ) := by
  have h := hasSum_sum (s := s) (fun p _ => (hasSum_mul_rankOne X (u p) (w p)).mul_left (c p))
  refine h.congr_fun ?_
  intro i
  simp only [basisDiagonal, ContinuousLinearMap.mul_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul, inner_sum,
    inner_smul_right]

lemma isDensityOp_of_hasSum (ρ : H →L[ℂ] H) (hpos : ρ.IsPositive)
    (h : HasSum (fun i => basisDiagonal referenceBasis ρ i) 1) :
    HayashiHoeffding.IsDensityOp ρ := by
  have hmod : hilbertOperatorModulus ρ = ρ := by
    unfold hilbertOperatorModulus
    apply hilbertPositiveSqrt_eq' _ ρ hpos
    have : adjoint ρ = ρ := (isSelfAdjoint_iff'.1 hpos.isSelfAdjoint)
    rw [this]
  refine ⟨(nonneg_iff_isPositive ρ).2 hpos, ?_, ?_⟩
  · unfold IsModulusTraceClass
    rw [hmod]
    exact (h.mapL Complex.reCLM).summable
  · exact h.tsum_eq

end TraceLemmas

section Tens

/-- The index box `{0,…,n-1}²`. -/
def box (n : ℕ) : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n

lemma sum_box_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ box n, f (p.2, p.1) = ∑ p ∈ box n, f p := by
  simp only [box, Finset.sum_product]
  exact Finset.sum_comm

lemma inner_sum_smul_sum (B : H →L[ℂ] H) (s : Finset ℕ) (c : ℕ → ℂ) (e : ℕ → H) :
    ⟪∑ j ∈ s, c j • e j, B (∑ i ∈ s, c i • e i)⟫_ℂ =
      ∑ j ∈ s, ∑ i ∈ s, (starRingEnd ℂ) (c j) * c i * ⟪e j, B (e i)⟫_ℂ := by
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, inner_smul_right]
  ring

lemma re_sum_tensor_nonneg (A B : H →L[ℂ] H) (hA : A.IsPositive) (hB : B.IsPositive)
    (e1 : ℕ → H) (n : ℕ) :
    0 ≤ RCLike.re (∑ p ∈ box n, ⟪e1 p.1, A (e1 p.2)⟫_ℂ * ⟪e1 p.2, B (e1 p.1)⟫_ℂ) := by
  set D := CFC.sqrt A with hDdef
  have hD : 0 ≤ D := CFC.sqrt_nonneg A
  have hDD : D * D = A := CFC.sqrt_mul_sqrt_self A ((nonneg_iff_isPositive A).2 hA)
  have hDsa : adjoint D = D :=
    isSelfAdjoint_iff'.1 ((nonneg_iff_isPositive D).1 hD).isSelfAdjoint
  have hA' : ∀ x y : H, ⟪x, A y⟫_ℂ = ⟪D x, D y⟫_ℂ := by
    intro x y
    rw [← hDD, ContinuousLinearMap.mul_apply, ← adjoint_inner_left, hDsa]
  set b := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) with hb
  have hterm : ∀ p : ℕ × ℕ, HasSum (fun k => ⟪D (e1 p.1), b k⟫_ℂ * ⟪b k, D (e1 p.2)⟫_ℂ *
      ⟪e1 p.2, B (e1 p.1)⟫_ℂ) (⟪e1 p.1, A (e1 p.2)⟫_ℂ * ⟪e1 p.2, B (e1 p.1)⟫_ℂ) := by
    intro p
    rw [hA']
    exact (b.hasSum_inner_mul_inner (D (e1 p.1)) (D (e1 p.2))).mul_right _
  have hsum := hasSum_sum (s := box n) (fun p _ => hterm p)
  set y : basisIndex ℂ H → H := fun k => ∑ i ∈ Finset.range n, ⟪D (e1 i), b k⟫_ℂ • e1 i
    with hy
  have hk : ∀ k, ∑ p ∈ box n, ⟪D (e1 p.1), b k⟫_ℂ * ⟪b k, D (e1 p.2)⟫_ℂ *
      ⟪e1 p.2, B (e1 p.1)⟫_ℂ = ⟪y k, B (y k)⟫_ℂ := by
    intro k
    simp only [hy]
    rw [inner_sum_smul_sum, box, Finset.sum_product]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [← inner_conj_symm (b k) (D (e1 j))]
    ring
  have hre := hsum.mapL Complex.reCLM
  refine hre.nonneg (fun k => ?_)
  simp only [Complex.reCLM_apply]
  rw [hk k]
  exact hB.re_inner_nonneg_right (y k)

end Tens

section Onb

variable {D : ℕ} {u : Fin D → H}

/-- `Π_u = Σ_i |u_i⟩⟨u_i|`. -/
def Pu (u : Fin D → H) : H →L[ℂ] H := ∑ i, rankOne ℂ (u i) (u i)

lemma Pu_apply (u : Fin D → H) (x : H) : Pu u x = ∑ i, ⟪u i, x⟫_ℂ • u i := by
  simp [Pu, rankOne_apply]

lemma inner_u (hu : Orthonormal ℂ u) (i j : Fin D) : ⟪u i, u j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 hu i j

lemma Pu_apply_u (hu : Orthonormal ℂ u) (j : Fin D) : Pu u (u j) = u j := by
  rw [Pu_apply]
  simp only [inner_u hu, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma Pu_adjoint (u : Fin D → H) : adjoint (Pu u) = Pu u := by
  simp [Pu, map_sum, adjoint_rankOne]

lemma Pu_mul_self (hu : Orthonormal ℂ u) : Pu u * Pu u = Pu u := by
  ext x
  rw [ContinuousLinearMap.mul_apply, Pu_apply u x, map_sum]
  simp only [map_smul, Pu_apply_u hu]

/-- An orthonormal basis of the (finite-dimensional) range of a star projection. -/
lemma proj_onb (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (hfin : FiniteDimensional ℂ (LinearMap.range (P : H →ₗ[ℂ] H))) :
    ∃ v : Fin (Module.finrank ℂ (LinearMap.range (P : H →ₗ[ℂ] H))) → H,
      Orthonormal ℂ v ∧ P = Pu v := by
  set R := LinearMap.range (P : H →ₗ[ℂ] H)
  set b := stdOrthonormalBasis ℂ R
  have hPa : adjoint P = P := isSelfAdjoint_iff'.1 hP.isSelfAdjoint
  have hPP : P * P = P := hP.isIdempotentElem
  have hfix : ∀ y ∈ R, P y = y := by
    rintro _ ⟨z, rfl⟩
    show P (P z) = P z
    rw [← ContinuousLinearMap.mul_apply, hPP]
  refine ⟨fun i => (b i : H), b.orthonormal.comp_linearIsometry R.subtypeₗᵢ, ?_⟩
  ext x
  have hx : P x ∈ R := ⟨x, rfl⟩
  have h := b.sum_repr' (⟨P x, hx⟩ : R)
  have h2 := congrArg (fun y : R => (y : H)) h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  rw [Pu_apply]
  conv_lhs => rw [← h2]
  apply Finset.sum_congr rfl
  intro i _
  rw [Submodule.coe_inner]
  congr 1
  show ⟪((b i : R) : H), P x⟫_ℂ = ⟪((b i : R) : H), x⟫_ℂ
  rw [← adjoint_inner_left, hPa, hfix _ (b i).2]

end Onb

section DecompU

variable {D : ℕ} {u : Fin D → H}

lemma decompU (hu : Orthonormal ℂ u) (Y : H →L[ℂ] H) (hY : 0 ≤ Y) :
    Pu u * Y * Pu u = ∑ j : Fin D,
        rankOne ℂ (CFC.sqrt (Pu u * Y * Pu u) (u j)) (CFC.sqrt (Pu u * Y * Pu u) (u j)) ∧
      (∀ j : Fin D, Pu u (CFC.sqrt (Pu u * Y * Pu u) (u j)) =
        CFC.sqrt (Pu u * Y * Pu u) (u j)) := by
  set P := Pu u with hPdef
  set X := P * Y * P with hXdef
  have hPa : adjoint P = P := Pu_adjoint u
  have hPP : P * P = P := Pu_mul_self hu
  have hXpos : X.IsPositive := by
    have h := ((nonneg_iff_isPositive Y).1 hY).adjoint_conj P
    rw [hPa] at h
    simpa [hXdef, mul_def, ContinuousLinearMap.comp_assoc] using h
  set S := CFC.sqrt X with hSdef
  have hSpos : S.IsPositive := (nonneg_iff_isPositive S).1 (CFC.sqrt_nonneg X)
  have hSa : adjoint S = S := isSelfAdjoint_iff'.1 hSpos.isSelfAdjoint
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X ((nonneg_iff_isPositive X).2 hXpos)
  have hSP : S * P = S := by
    ext x
    have hz : X (x - P x) = 0 := by
      rw [hXdef, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub,
        ← ContinuousLinearMap.mul_apply P P x, hPP, sub_self, map_zero, map_zero]
    have h0 : S (x - P x) = 0 := by
      have h1 : ⟪S (x - P x), S (x - P x)⟫_ℂ = 0 := by
        have := adjoint_inner_right S (x - P x) (S (x - P x))
        rw [hSa] at this
        rw [← this, ← ContinuousLinearMap.mul_apply S S, hSS, hz, inner_zero_right]
      exact inner_self_eq_zero.1 h1
    rw [ContinuousLinearMap.mul_apply]
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hPS : P * S = S := by
    have h := congrArg adjoint hSP
    rw [mul_def, adjoint_comp, hSa, hPa, ← mul_def] at h
    exact h
  have hSe : ∀ (j : Fin D) (x : H), ⟪S (u j), x⟫_ℂ = ⟪u j, S x⟫_ℂ := by
    intro j x; rw [← adjoint_inner_left, hSa]
  refine ⟨?_, ?_⟩
  · ext x
    calc X x = S (S x) := by rw [← hSS]; rfl
      _ = S (P (S x)) := by rw [← ContinuousLinearMap.mul_apply S P, hSP]
      _ = ∑ j : Fin D, ⟪u j, S x⟫_ℂ • S (u j) := by
          rw [hPdef, Pu_apply, map_sum]; simp only [map_smul]
      _ = ∑ j : Fin D, ⟪S (u j), x⟫_ℂ • S (u j) := by simp only [hSe]
      _ = (∑ j : Fin D, rankOne ℂ (S (u j)) (S (u j))) x := by
          simp [rankOne_apply]
  · intro j
    rw [← ContinuousLinearMap.mul_apply P S, hPS]

end DecompU

section Gram

open JLAux

variable {D : ℕ} {u : Fin D → H}

/-- Row vectors `a_r = Σ_i ±u_i`. -/
def avec (u : Fin D → H) {k : ℕ} (A : Fin k → Fin D → Bool) (r : Fin k) : H :=
  ∑ i, ((sg (A r i) : ℝ) : ℂ) • u i

/-- Coordinates of a vector in the family `u`. -/
def coords (u : Fin D → H) (v : H) : Fin D → ℂ := fun l => ⟪u l, v⟫_ℂ

lemma inner_avec (u : Fin D → H) {k : ℕ} (A : Fin k → Fin D → Bool) (r : Fin k) (v : H) :
    ⟪avec u A r, v⟫_ℂ = ∑ i, ((sg (A r i) : ℝ) : ℂ) * coords u v i := by
  simp [avec, coords, sum_inner, inner_smul_left, Complex.conj_ofReal]

lemma norm_sq_inner_avec (u : Fin D → H) {k : ℕ} (A : Fin k → Fin D → Bool) (r : Fin k) (v : H) :
    ‖⟪avec u A r, v⟫_ℂ‖ ^ 2 = Xc (coords u v) (A r) := by
  rw [inner_avec, Complex.sq_norm, Complex.normSq_apply, Xc]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

lemma inner_avec_self (hu : Orthonormal ℂ u) {k : ℕ} (A : Fin k → Fin D → Bool) (r : Fin k) :
    ⟪avec u A r, avec u A r⟫_ℂ = D := by
  rw [inner_avec]
  have hc : ∀ i, coords u (avec u A r) i = ((sg (A r i) : ℝ) : ℂ) := by
    intro i
    simp only [coords, avec, inner_sum, inner_smul_right, inner_u hu, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hc, ← Complex.ofReal_mul]
  have : ∀ i, sg (A r i) * sg (A r i) = 1 := fun i => by rw [← sq, sg_sq]
  simp only [this, Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- The Gram state `ρ_A = (kD)⁻¹ Σ_r |a_r⟩⟨a_r|`. -/
def rhoG (u : Fin D → H) {k : ℕ} (A : Fin k → Fin D → Bool) : H →L[ℂ] H :=
  ∑ r, (((1 : ℝ) / (k * D) : ℝ) : ℂ) • rankOne ℂ (avec u A r) (avec u A r)

/-- The maximally mixed state `τ_u = D⁻¹ Σ_i |u_i⟩⟨u_i|`. -/
def tauU (u : Fin D → H) : H →L[ℂ] H :=
  ∑ i, (((1 : ℝ) / D : ℝ) : ℂ) • rankOne ℂ (u i) (u i)

lemma hasSum_rhoG (X : H →L[ℂ] H) (u : Fin D → H) {k : ℕ} (A : Fin k → Fin D → Bool) :
    HasSum (fun i => basisDiagonal referenceBasis (X * rhoG u A) i)
      (∑ r, (((1 : ℝ) / (k * D) : ℝ) : ℂ) * ⟪avec u A r, X (avec u A r)⟫_ℂ) :=
  hasSum_mul_finrank X Finset.univ (fun _ => (((1 : ℝ) / (k * D) : ℝ) : ℂ)) (avec u A) (avec u A)

lemma hasSum_tauU (X : H →L[ℂ] H) (u : Fin D → H) :
    HasSum (fun i => basisDiagonal referenceBasis (X * tauU u) i)
      (∑ i, (((1 : ℝ) / D : ℝ) : ℂ) * ⟪u i, X (u i)⟫_ℂ) :=
  hasSum_mul_finrank X Finset.univ (fun _ => (((1 : ℝ) / D : ℝ) : ℂ)) u u

lemma tr_rhoG (X : H →L[ℂ] H) (u : Fin D → H) {k : ℕ} (A : Fin k → Fin D → Bool) :
    tr (X * rhoG u A) = (1 / (k * D)) * ∑ r, RCLike.re ⟪avec u A r, X (avec u A r)⟫_ℂ := by
  unfold tr basisOperatorTrace
  rw [(hasSum_rhoG X u A).tsum_eq, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  rw [Complex.re_ofReal_mul]; rfl

lemma tr_tauU (X : H →L[ℂ] H) (u : Fin D → H) :
    tr (X * tauU u) = (1 / D) * ∑ i, RCLike.re ⟪u i, X (u i)⟫_ℂ := by
  unfold tr basisOperatorTrace
  rw [(hasSum_tauU X u).tsum_eq, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  rw [Complex.re_ofReal_mul]; rfl

lemma rhoG_density (hu : Orthonormal ℂ u) (hD : 0 < D) {k : ℕ} (hk : 0 < k)
    (A : Fin k → Fin D → Bool) : HayashiHoeffding.IsDensityOp (rhoG u A) := by
  apply isDensityOp_of_hasSum
  · unfold rhoG
    refine isPositive_sum _ (fun r _ => (isPos_rankOne_self _).smul_of_nonneg ?_)
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (k * D))
  · have h := hasSum_rhoG 1 u A
    rw [one_mul] at h
    convert h using 1
    simp only [ContinuousLinearMap.one_apply, inner_avec_self hu, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    push_cast
    field_simp

lemma tauU_density (hu : Orthonormal ℂ u) (hD : 0 < D) : HayashiHoeffding.IsDensityOp (tauU u) := by
  apply isDensityOp_of_hasSum
  · unfold tauU
    refine isPositive_sum _ (fun r _ => (isPos_rankOne_self _).smul_of_nonneg ?_)
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / D)
  · have h := hasSum_tauU 1 u
    rw [one_mul] at h
    convert h using 1
    simp only [ContinuousLinearMap.one_apply, inner_u hu, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    push_cast
    field_simp

end Gram

section Pseudo

open JLAux

variable {D : ℕ} {u : Fin D → H}

lemma Pu_avec (hu : Orthonormal ℂ u) {k : ℕ} (A : Fin k → Fin D → Bool) (r : Fin k) :
    Pu u (avec u A r) = avec u A r := by
  simp only [avec, map_sum, map_smul, Pu_apply_u hu]

lemma inner_E_eq (hu : Orthonormal ℂ u) (E : H →L[ℂ] H) (hE : 0 ≤ E) (w : H) (hw : Pu u w = w) :
    RCLike.re ⟪w, E w⟫_ℂ =
      ∑ j : Fin D, ‖⟪w, CFC.sqrt (Pu u * E * Pu u) (u j)⟫_ℂ‖ ^ 2 := by
  have hd := (decompU hu E hE).1
  have h1 : ⟪w, E w⟫_ℂ = ⟪w, (Pu u * E * Pu u) w⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hw,
      ← adjoint_inner_left (Pu u) (E w) w, Pu_adjoint, hw]
  rw [h1]
  conv_lhs => rw [hd]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, rankOne_apply, inner_sum,
    inner_smul_right, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← inner_conj_symm (CFC.sqrt (Pu u * E * Pu u) (u j)) w, Complex.conj_mul']
  norm_cast

lemma nsq_coords (hu : Orthonormal ℂ u) (v : H) :
    nsq (coords u v) = ∑ i : Fin D, ‖⟪u i, v⟫_ℂ‖ ^ 2 := by
  simp only [nsq, coords]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma pseudo (hu : Orthonormal ℂ u) (hD : 0 < D) (E : H →L[ℂ] H) (hE : 0 ≤ E) {k : ℕ} (hk : 0 < k)
    (A : Fin k → Fin D → Bool) (ε : ℝ)
    (hJL : ∀ j : Fin D, |∑ r, Xc (coords u (CFC.sqrt (Pu u * E * Pu u) (u j))) (A r) -
        k * nsq (coords u (CFC.sqrt (Pu u * E * Pu u) (u j)))| ≤
        ε * k * nsq (coords u (CFC.sqrt (Pu u * E * Pu u) (u j)))) :
    |tr (E * rhoG u A) - tr (E * tauU u)| ≤ ε * tr (E * tauU u) := by
  set v : Fin D → H := fun j => CFC.sqrt (Pu u * E * Pu u) (u j) with hv
  have hρ : tr (E * rhoG u A) =
      (1 / (k * D)) * ∑ j, ∑ r, Xc (coords u (v j)) (A r) := by
    rw [tr_rhoG]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [inner_E_eq hu E hE _ (Pu_avec hu A r)]
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_sq_inner_avec]
  have hτ : tr (E * tauU u) = (1 / D) * ∑ j, nsq (coords u (v j)) := by
    rw [tr_tauU]
    congr 1
    simp only [nsq_coords hu]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_E_eq hu E hE _ (Pu_apply_u hu i)]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [hρ, hτ]
  have key : |∑ j, ∑ r, Xc (coords u (v j)) (A r) - k * ∑ j, nsq (coords u (v j))| ≤
      ε * k * ∑ j, nsq (coords u (v j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum (fun j _ => hJL j)
  have e : 1 / (k * D) * ∑ j, ∑ r, Xc (coords u (v j)) (A r) - 1 / D * ∑ j, nsq (coords u (v j)) =
      (1 / (k * D)) * (∑ j, ∑ r, Xc (coords u (v j)) (A r) - k * ∑ j, nsq (coords u (v j))) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 1 / (k * D) * |∑ j, ∑ r, Xc (coords u (v j)) (A r) - k * ∑ j, nsq (coords u (v j))|
      ≤ 1 / (k * D) * (ε * k * ∑ j, nsq (coords u (v j))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = ε * (1 / D * ∑ j, nsq (coords u (v j))) := by field_simp

end Pseudo

section TN

variable {D : ℕ} {u : Fin D → H}

lemma sqrt_PYP_supp (hu : Orthonormal ℂ u) (Y : H →L[ℂ] H) (hY : 0 ≤ Y) :
    CFC.sqrt (Pu u * Y * Pu u) * Pu u = CFC.sqrt (Pu u * Y * Pu u) ∧
      Pu u * CFC.sqrt (Pu u * Y * Pu u) = CFC.sqrt (Pu u * Y * Pu u) := by
  set P := Pu u with hPdef
  set X := P * Y * P with hXdef
  have hPa : adjoint P = P := Pu_adjoint u
  have hPP : P * P = P := Pu_mul_self hu
  have hXpos : X.IsPositive := by
    have h := ((nonneg_iff_isPositive Y).1 hY).adjoint_conj P
    rw [hPa] at h
    simpa [hXdef, mul_def, ContinuousLinearMap.comp_assoc] using h
  set S := CFC.sqrt X with hSdef
  have hSpos : S.IsPositive := (nonneg_iff_isPositive S).1 (CFC.sqrt_nonneg X)
  have hSa : adjoint S = S := isSelfAdjoint_iff'.1 hSpos.isSelfAdjoint
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X ((nonneg_iff_isPositive X).2 hXpos)
  have hSP : S * P = S := by
    ext x
    have hz : X (x - P x) = 0 := by
      rw [hXdef, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub,
        ← ContinuousLinearMap.mul_apply P P x, hPP, sub_self, map_zero, map_zero]
    have h0 : S (x - P x) = 0 := by
      have h1 : ⟪S (x - P x), S (x - P x)⟫_ℂ = 0 := by
        have := adjoint_inner_right S (x - P x) (S (x - P x))
        rw [hSa] at this
        rw [← this, ← ContinuousLinearMap.mul_apply S S, hSS, hz, inner_zero_right]
      exact inner_self_eq_zero.1 h1
    rw [ContinuousLinearMap.mul_apply]
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨hSP, ?_⟩
  have h := congrArg adjoint hSP
  rw [mul_def, adjoint_comp, hSa, hPa, ← mul_def] at h
  exact h

/-- Expansion of an operator supported on `span u`. -/
lemma expand_supp (hu : Orthonormal ℂ u) (Z : H →L[ℂ] H) (hZ : Pu u * Z * Pu u = Z) :
    Z = ∑ p : Fin D × Fin D, ⟪u p.1, Z (u p.2)⟫_ℂ • rankOne ℂ (u p.1) (u p.2) := by
  ext x
  conv_lhs => rw [← hZ]
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Pu_apply, Pu_apply u x,
    map_sum]
  simp only [map_smul, inner_sum, inner_smul_right, Finset.sum_smul]
  rw [Finset.sum_comm, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    rankOne_apply, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro l _
  congr 1; ring

lemma hasSum_supp (hu : Orthonormal ℂ u) (W Z : H →L[ℂ] H) (hZ : Pu u * Z * Pu u = Z) :
    HasSum (fun i => basisDiagonal referenceBasis (W * Z) i)
      (∑ p : Fin D × Fin D, ⟪u p.1, Z (u p.2)⟫_ℂ * ⟪u p.2, W (u p.1)⟫_ℂ) := by
  have h := hasSum_mul_finrank W Finset.univ (fun p : Fin D × Fin D => ⟪u p.1, Z (u p.2)⟫_ℂ)
    (fun p => u p.1) (fun p => u p.2)
  rw [← expand_supp hu Z hZ] at h
  exact h

lemma tr_supp (hu : Orthonormal ℂ u) (W Z : H →L[ℂ] H) (hZ : Pu u * Z * Pu u = Z) :
    tr (W * Z) = RCLike.re (∑ p : Fin D × Fin D, ⟪u p.1, Z (u p.2)⟫_ℂ * ⟪u p.2, W (u p.1)⟫_ℂ) := by
  unfold tr basisOperatorTrace
  rw [(hasSum_supp hu W Z hZ).tsum_eq]
  rfl

end TN

section TN2

variable {D : ℕ} {u : Fin D → H}

lemma re_tr_pos (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hB : 0 ≤ B) (u : Fin D → H) :
    0 ≤ RCLike.re (∑ p : Fin D × Fin D, ⟪u p.1, A (u p.2)⟫_ℂ * ⟪u p.2, B (u p.1)⟫_ℂ) := by
  set e1 : ℕ → H := fun n => if h : n < D then u ⟨n, h⟩ else 0 with he1
  have h := re_sum_tensor_nonneg A B ((nonneg_iff_isPositive A).1 hA)
    ((nonneg_iff_isPositive B).1 hB) e1 D
  have e : ∑ p ∈ box D, ⟪e1 p.1, A (e1 p.2)⟫_ℂ * ⟪e1 p.2, B (e1 p.1)⟫_ℂ =
      ∑ p : Fin D × Fin D, ⟪u p.1, A (u p.2)⟫_ℂ * ⟪u p.2, B (u p.1)⟫_ℂ := by
    rw [box, Finset.sum_product, Finset.sum_range, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl; intro l _
    simp only [he1, Fin.is_lt, dif_pos, Fin.eta]
  rw [e] at h
  exact h

lemma Pu_supp_rankOne (hu : Orthonormal ℂ u) (a : H) (ha : Pu u a = a) :
    Pu u * rankOne ℂ a a * Pu u = rankOne ℂ a a := by
  ext x
  simp only [ContinuousLinearMap.mul_apply, rankOne_apply, map_smul, ha]
  congr 1
  rw [← adjoint_inner_left, Pu_adjoint, ha]

lemma traceNorm_ge (hu : Orthonormal ℂ u) (X : H →L[ℂ] H) (hXsa : IsSelfAdjoint X)
    (hX : Pu u * X * Pu u = X) (Q : H →L[ℂ] H) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    |tr (Q * X)| ≤ modulusTraceNorm X := by
  set P := Pu u with hPdef
  have hPa : adjoint P = P := Pu_adjoint u
  have hPP : P * P = P := Pu_mul_self hu
  have hXa : adjoint X = X := isSelfAdjoint_iff'.1 hXsa
  -- the support of `|X|`
  set Y := X * P * X with hY
  have hYpos : 0 ≤ Y := by
    have e : (adjoint (P ∘L X)) ∘L (P ∘L X) = Y := by
      rw [adjoint_comp, hPa, hXa, hY]
      ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply]
      rw [← ContinuousLinearMap.mul_apply P P, hPP]
    have := isPositive_adjoint_comp_self (P ∘L X)
    rw [e] at this
    exact (nonneg_iff_isPositive _).2 this
  have hXX : star X * X = P * Y * P := by
    rw [hXsa.star_eq]
    conv_lhs => rw [← hX]
    rw [hY]
    calc P * X * P * (P * X * P) = P * (X * (P * P) * X) * P := by noncomm_ring
      _ = P * (X * P * X) * P := by rw [hPP]
  set Aabs := CFC.abs X with hAabs
  have hAeq : Aabs = CFC.sqrt (P * Y * P) := by rw [hAabs, CFC.abs, hXX]
  have hsupp := sqrt_PYP_supp hu Y hYpos
  have hAsupp : P * Aabs * P = Aabs := by
    rw [hAeq, mul_assoc, hsupp.1, hsupp.2]
  have hmod : hilbertOperatorModulus X = Aabs := by
    unfold hilbertOperatorModulus
    apply hilbertPositiveSqrt_eq' _ _ ((nonneg_iff_isPositive _).1 (CFC.abs_nonneg X))
    rw [← mul_def, CFC.abs_mul_abs, ContinuousLinearMap.star_eq_adjoint]
    rfl
  -- positive and negative parts
  have hpos : Aabs + X = (2 : ℕ) • X⁺ := CFC.abs_add_self X hXsa
  have hneg : Aabs - X = (2 : ℕ) • X⁻ := CFC.abs_sub_self X hXsa
  have hXp : X⁺ = (1 / 2 : ℂ) • (Aabs + X) := by
    rw [hpos, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
  have hXn : X⁻ = (1 / 2 : ℂ) • (Aabs - X) := by
    rw [hneg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
  have hXpsupp : P * X⁺ * P = X⁺ := by
    rw [hXp, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hAsupp, hX]
  have hXnsupp : P * X⁻ * P = X⁻ := by
    rw [hXn, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hAsupp, hX]
  have hdec : X = X⁺ - X⁻ := (CFC.posPart_sub_negPart X hXsa).symm
  have hAdec : Aabs = X⁺ + X⁻ := by
    rw [hXp, hXn, ← smul_add]
    have e2 : (Aabs + X) + (Aabs - X) = (2 : ℂ) • Aabs := by rw [two_smul]; abel
    rw [e2, smul_smul]; norm_num
  -- traces
  have htrQ : tr (Q * X) = tr (Q * X⁺) - tr (Q * X⁻) := by
    have h := (hasSum_supp hu Q _ hXpsupp).sub (hasSum_supp hu Q _ hXnsupp)
    have h' : HasSum (fun i => basisDiagonal referenceBasis (Q * X) i)
        ((∑ p : Fin D × Fin D, ⟪u p.1, X⁺ (u p.2)⟫_ℂ * ⟪u p.2, Q (u p.1)⟫_ℂ) -
          (∑ p : Fin D × Fin D, ⟪u p.1, X⁻ (u p.2)⟫_ℂ * ⟪u p.2, Q (u p.1)⟫_ℂ)) := by
      refine h.congr_fun (fun i => ?_)
      conv_lhs => rw [hdec]
      simp only [basisDiagonal, mul_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
    unfold tr basisOperatorTrace
    rw [h'.tsum_eq, (hasSum_supp hu Q _ hXpsupp).tsum_eq, (hasSum_supp hu Q _ hXnsupp).tsum_eq,
      Complex.sub_re]
  have hle : ∀ Z : H →L[ℂ] H, 0 ≤ Z → P * Z * P = Z → 0 ≤ tr (Q * Z) ∧ tr (Q * Z) ≤ tr (1 * Z) := by
    intro Z hZ hZs
    rw [tr_supp hu Q Z hZs, tr_supp hu 1 Z hZs]
    refine ⟨re_tr_pos Z Q hZ hQ0 u, ?_⟩
    have h1 := re_tr_pos Z (1 - Q) hZ (sub_nonneg.2 hQ1) u
    simp only [ContinuousLinearMap.sub_apply, inner_sub_right, mul_sub, Finset.sum_sub_distrib,
      map_sub] at h1
    linarith
  have hN : modulusTraceNorm X = tr (1 * X⁺) + tr (1 * X⁻) := by
    unfold modulusTraceNorm
    rw [hmod]
    have h := hasSum_supp hu 1 Aabs hAsupp
    rw [one_mul] at h
    have h2 : HasSum (fun i => RCLike.re (basisDiagonal referenceBasis Aabs i))
        (RCLike.re (∑ p : Fin D × Fin D, ⟪u p.1, Aabs (u p.2)⟫_ℂ *
          ⟪u p.2, (1 : H →L[ℂ] H) (u p.1)⟫_ℂ)) := h.mapL Complex.reCLM
    rw [h2.tsum_eq]
    have e : tr (1 * X⁺) + tr (1 * X⁻) = tr (1 * Aabs) := by
      rw [tr_supp hu 1 _ hXpsupp, tr_supp hu 1 _ hXnsupp, tr_supp hu 1 _ hAsupp, ← map_add,
        ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro p _
      rw [hAdec, ContinuousLinearMap.add_apply, inner_add_right, add_mul]
    rw [e, tr_supp hu 1 _ hAsupp]
  have h1 := hle _ (CFC.posPart_nonneg X) hXpsupp
  have h2 := hle _ (CFC.negPart_nonneg X) hXnsupp
  rw [htrQ, hN, abs_le]
  constructor <;> linarith

end TN2

section TDist

variable {D D' DL : ℕ} {u : Fin D → H} {u' : Fin D' → H} {uL : Fin DL → H}

lemma effect_of_form (X : H →L[ℂ] H) (hsa : IsSelfAdjoint X)
    (h0 : ∀ x, 0 ≤ RCLike.re ⟪X x, x⟫_ℂ) (h1 : ∀ x, RCLike.re ⟪X x, x⟫_ℂ ≤ ‖x‖ ^ 2) :
    0 ≤ X ∧ X ≤ 1 := by
  refine ⟨(nonneg_iff_isPositive X).2 ⟨hsa.isSymmetric, fun x => ?_⟩, ?_⟩
  · rw [reApplyInnerSelf_apply]; exact h0 x
  · rw [ContinuousLinearMap.le_def]
    have h1sa : IsSelfAdjoint (1 : H →L[ℂ] H) := star_one _
    refine ⟨(h1sa.sub hsa).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      inner_sub_left, map_sub, inner_self_eq_norm_sq]
    have := h1 x
    linarith

lemma re_inner_Pu (u : Fin D → H) (x : H) :
    RCLike.re ⟪Pu u x, x⟫_ℂ = ∑ i, ‖⟪u i, x⟫_ℂ‖ ^ 2 := by
  rw [Pu_apply, sum_inner, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, Complex.conj_mul']
  norm_cast

lemma Pu_effect (hu : Orthonormal ℂ u) : 0 ≤ Pu u ∧ Pu u ≤ 1 := by
  apply effect_of_form
  · exact isSelfAdjoint_iff'.2 (Pu_adjoint u)
  · intro x; rw [re_inner_Pu]; positivity
  · intro x; rw [re_inner_Pu]
    exact Orthonormal.sum_inner_products_le (s := Finset.univ) x hu

lemma fix_avec (hfix : ∀ i, Pu uL (u i) = u i) {k : ℕ} (A : Fin k → Fin D → Bool) (r : Fin k) :
    Pu uL (avec u A r) = avec u A r := by
  simp only [avec, map_sum, map_smul, hfix]

lemma supp_rhoG (huL : Orthonormal ℂ uL) (hfix : ∀ i, Pu uL (u i) = u i) {k : ℕ}
    (A : Fin k → Fin D → Bool) : Pu uL * rhoG u A * Pu uL = rhoG u A := by
  unfold rhoG
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_smul_comm, smul_mul_assoc, Pu_supp_rankOne huL _ (fix_avec hfix A r)]

lemma supp_tauU (huL : Orthonormal ℂ uL) (hfix : ∀ i, Pu uL (u' i) = u' i) :
    Pu uL * tauU u' * Pu uL = tauU u' := by
  unfold tauU
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_smul_comm, smul_mul_assoc, Pu_supp_rankOne huL _ (hfix r)]

lemma tr_sub_rt (Q : H →L[ℂ] H) {k : ℕ} (A : Fin k → Fin D → Bool) :
    tr (Q * (rhoG u A - tauU u')) = tr (Q * rhoG u A) - tr (Q * tauU u') := by
  have h := (hasSum_rhoG Q u A).sub (hasSum_tauU Q u')
  have h' : HasSum (fun i => basisDiagonal referenceBasis (Q * (rhoG u A - tauU u')) i)
      ((∑ r, (((1 : ℝ) / (k * D) : ℝ) : ℂ) * ⟪avec u A r, Q (avec u A r)⟫_ℂ) -
        (∑ i, (((1 : ℝ) / D' : ℝ) : ℂ) * ⟪u' i, Q (u' i)⟫_ℂ)) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, mul_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, (hasSum_rhoG Q u A).tsum_eq, (hasSum_tauU Q u').tsum_eq, Complex.sub_re]

lemma rhoG_sa {k : ℕ} (A : Fin k → Fin D → Bool) : IsSelfAdjoint (rhoG u A) := by
  have : (rhoG u A).IsPositive := by
    unfold rhoG
    refine isPositive_sum _ (fun r _ => (isPos_rankOne_self _).smul_of_nonneg ?_)
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (k * D))
  exact this.isSelfAdjoint

lemma tauU_sa : IsSelfAdjoint (tauU u') := by
  have : (tauU u').IsPositive := by
    unfold tauU
    refine isPositive_sum _ (fun r _ => (isPos_rankOne_self _).smul_of_nonneg ?_)
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / D')
  exact this.isSelfAdjoint

lemma tr_Pu_tauU (hu' : Orthonormal ℂ u') (hD' : 0 < D') : tr (Pu u' * tauU u') = 1 := by
  rw [tr_tauU]
  simp only [Pu_apply_u hu']
  have : ∀ i, RCLike.re ⟪u' i, u' i⟫_ℂ = 1 := by
    intro i; rw [inner_u hu', if_pos rfl]; rfl
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (0 : ℝ) < D' := by exact_mod_cast hD'
  field_simp

/-- Case 1 test: the projection onto the span of the rows. -/
lemma case1 (hu : Orthonormal ℂ u) (hD : 0 < D) {k : ℕ} (hk : 0 < k) (A : Fin k → Fin D → Bool)
    (hu' : Orthonormal ℂ u') (hD' : 0 < D') (hk6 : 6 * k ≤ 5 * D') :
    ∃ (m : ℕ) (w : Fin m → H), Orthonormal ℂ w ∧ tr (Pu w * rhoG u A) = 1 ∧
      tr (Pu w * tauU u') ≤ 5 / 6 := by
  set K := Submodule.span ℂ (Set.range (avec u A)) with hK
  haveI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  set b := stdOrthonormalBasis ℂ K
  refine ⟨Module.finrank ℂ K, fun i => (b i : H), b.orthonormal.comp_linearIsometry K.subtypeₗᵢ,
    ?_, ?_⟩
  · have hfixK : ∀ x ∈ K, Pu (fun i => (b i : H)) x = x := by
      intro x hx
      have h := b.sum_repr' (⟨x, hx⟩ : K)
      have h2 := congrArg (fun y : K => (y : H)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      rw [Pu_apply]
      conv_rhs => rw [← h2]
      apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.coe_inner]
    rw [tr_rhoG]
    have : ∀ r, RCLike.re ⟪avec u A r, Pu (fun i => (b i : H)) (avec u A r)⟫_ℂ = D := by
      intro r
      rw [hfixK _ (Submodule.subset_span ⟨r, rfl⟩), inner_avec_self hu]; rfl
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have : (0 : ℝ) < D := by exact_mod_cast hD
    field_simp
  · rw [tr_tauU]
    have e : ∀ i, RCLike.re ⟪u' i, Pu (fun i => (b i : H)) (u' i)⟫_ℂ =
        ∑ j, ‖⟪u' i, (b j : H)⟫_ℂ‖ ^ 2 := by
      intro i
      have h1 : RCLike.re ⟪u' i, Pu (fun i => (b i : H)) (u' i)⟫_ℂ =
          RCLike.re ⟪Pu (fun i => (b i : H)) (u' i), u' i⟫_ℂ := by
        rw [← inner_conj_symm]; exact RCLike.conj_re _
      rw [h1, re_inner_Pu]
      apply Finset.sum_congr rfl; intro j _
      rw [norm_inner_symm]
    simp only [e]
    rw [Finset.sum_comm]
    have hB : ∀ j, ∑ i, ‖⟪u' i, (b j : H)⟫_ℂ‖ ^ 2 ≤ 1 := by
      intro j
      have := Orthonormal.sum_inner_products_le (s := Finset.univ) (b j : H) hu'
      have hn : ‖(b j : H)‖ = 1 := by
        rw [← Submodule.coe_norm]; exact b.orthonormal.1 j
      rw [hn, one_pow] at this
      exact this
    have hsum : ∑ j, ∑ i, ‖⟪u' i, (b j : H)⟫_ℂ‖ ^ 2 ≤ (Module.finrank ℂ K : ℝ) := by
      calc ∑ j, ∑ i, ‖⟪u' i, (b j : H)⟫_ℂ‖ ^ 2 ≤ ∑ _j : Fin (Module.finrank ℂ K), (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => hB j)
        _ = Module.finrank ℂ K := by simp
    have hfr : Module.finrank ℂ K ≤ k := by
      have := finrank_range_le_card (R := ℂ) (avec u A)
      simpa [Set.finrank, Fintype.card_fin] using this
    have hD'r : (0 : ℝ) < D' := by exact_mod_cast hD'
    have hk6r : (6 : ℝ) * k ≤ 5 * D' := by exact_mod_cast hk6
    have hfrr : (Module.finrank ℂ K : ℝ) ≤ k := by exact_mod_cast hfr
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD'r]
    linarith

lemma trace_lower (huL : Orthonormal ℂ uL) (hu : Orthonormal ℂ u) (hD : 0 < D) {k : ℕ}
    (hk : 0 < k) (A : Fin k → Fin D → Bool) (hu' : Orthonormal ℂ u') (hD' : 0 < D')
    (hfix : ∀ i, Pu uL (u i) = u i) (hfix' : ∀ i, Pu uL (u' i) = u' i)
    (hcase : 6 * k ≤ 5 * D' ∨ tr (Pu u' * rhoG u A) ≤ 5 / 6) :
    1 / 6 ≤ modulusTraceNorm (rhoG u A - tauU u') := by
  have hsa : IsSelfAdjoint (rhoG u A - tauU u') := (rhoG_sa A).sub tauU_sa
  have hsupp : Pu uL * (rhoG u A - tauU u') * Pu uL = rhoG u A - tauU u' := by
    rw [mul_sub, sub_mul, supp_rhoG huL hfix, supp_tauU huL hfix']
  rcases hcase with h | h
  · obtain ⟨m, w, hw, h1, h2⟩ := case1 hu hD hk A hu' hD' h
    have := traceNorm_ge huL _ hsa hsupp (Pu w) (Pu_effect hw).1 (Pu_effect hw).2
    rw [tr_sub_rt, h1] at this
    have h3 : 1 / 6 ≤ |1 - tr (Pu w * tauU u')| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  · have := traceNorm_ge huL _ hsa hsupp (Pu u') (Pu_effect hu').1 (Pu_effect hu').2
    rw [tr_sub_rt, tr_Pu_tauU hu' hD'] at this
    have h3 : 1 / 6 ≤ |tr (Pu u' * rhoG u A) - 1| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    linarith

end TDist

section Glue

open scoped symmDiff

variable {Ω : Type*} [MeasurableSpace Ω]

lemma finset_union_mem (S : Set (Set Ω)) (hS : IsSetSemiring S)
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B → A ∪ B ∈ S) :
    ∀ s : Finset (Set Ω), (↑s ⊆ S) → (↑s : Set (Set Ω)).PairwiseDisjoint id →
      (⋃ q ∈ s, q) ∈ S := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simpa using hS.empty_mem
  | insert a s ha ih =>
    intro hsub hpd
    rw [Finset.set_biUnion_insert]
    have hsub' : (↑s : Set (Set Ω)) ⊆ S := fun x hx => hsub (by simp [hx])
    have hpd' : (↑s : Set (Set Ω)).PairwiseDisjoint id :=
      hpd.subset (by intro x hx; simp [hx])
    apply hdisj a (hsub (by simp)) _ (ih hsub' hpd')
    rw [Set.disjoint_iUnion₂_right]
    intro q hq
    have hne : a ≠ q := fun h => ha (h ▸ hq)
    exact hpd (by simp) (by simp [hq]) hne

lemma add_finset (μ : Set Ω → ℝ)
    (hadd : ∀ F G, MeasurableSet F → MeasurableSet G → Disjoint F G → μ (F ∪ G) = μ F + μ G)
    (hempty : μ ∅ = 0) {ι : Type*} (s : Finset ι) (F : ι → Set Ω)
    (hF : ∀ i ∈ s, MeasurableSet (F i)) (hd : (↑s : Set ι).PairwiseDisjoint F) :
    μ (⋃ i ∈ s, F i) = ∑ i ∈ s, μ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hempty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hF' : ∀ i ∈ s, MeasurableSet (F i) := fun i hi => hF i (by simp [hi])
    have hd' : (↑s : Set ι).PairwiseDisjoint F := hd.subset (by intro x hx; simp [hx])
    rw [hadd _ _ (hF a (by simp)) (Finset.measurableSet_biUnion _ hF'), ih hF' hd']
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    exact hd (by simp) (by simp [hi]) hne

lemma approx_bound (S : Set (Set Ω)) (hS : IsSetSemiring S)
    (hgen : MeasurableSpace.generateFrom S = ‹MeasurableSpace Ω›)
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B → A ∪ B ∈ S) (huniv : Set.univ ∈ S)
    (μ : Set Ω → ℝ)
    (hadd : ∀ F G, MeasurableSet F → MeasurableSet G → Disjoint F G → μ (F ∪ G) = μ F + μ G)
    (lam : Measure Ω) [IsFiniteMeasure lam] (hlam : ∀ E, MeasurableSet E → |μ E| ≤ (lam E).toReal)
    (θ : ℝ) (hSb : ∀ F ∈ S, |μ F| ≤ θ) :
    ∀ F, MeasurableSet F → |μ F| ≤ θ := by
  intro F hF
  by_contra hneg
  push_neg at hneg
  set δ := |μ F| - θ with hδ
  have hδpos : 0 < δ := by linarith
  have hSm : ∀ A ∈ S, MeasurableSet A := by
    intro A hA
    have := MeasurableSpace.measurableSet_generateFrom hA
    rw [hgen] at this
    exact this
  have h'C : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ S ∧ lam (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, by simpa using huniv, by simp⟩
  obtain ⟨t, ht, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (μ := lam) hS h'C hgen.symm hF (ENNReal.ofReal_pos.2 hδpos)
  obtain ⟨P, hP⟩ := hS.mem_supClosure_iff.1 ht
  have ht_eq : t = ⋃ q ∈ P.parts, q := by
    conv_lhs => rw [← P.sup_parts]
    rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion]
    rfl
  have htS : t ∈ S := by
    rw [ht_eq]
    exact finset_union_mem S hS hdisj P.parts hP (fun a ha b hb hab => P.disjoint ha hb hab)
  have htm : MeasurableSet t := hSm t htS
  have hsF : μ F = μ (F ∩ t) + μ (F \ t) := by
    rw [← hadd _ _ (hF.inter htm) (hF.diff htm) Set.disjoint_sdiff_inter.symm,
      Set.inter_union_diff]
  have hst : μ t = μ (F ∩ t) + μ (t \ F) := by
    rw [Set.inter_comm, ← hadd _ _ (htm.inter hF) (htm.diff hF)
      Set.disjoint_sdiff_inter.symm, Set.inter_union_diff]
  have hsym : lam (t ∆ F) = lam (t \ F) + lam (F \ t) := by
    rw [Set.symmDiff_def, measure_union disjoint_sdiff_sdiff (hF.diff htm)]
  rw [hsym] at hlt
  have h1 := hlam _ (htm.diff hF)
  have h2 := hlam _ (hF.diff htm)
  have hsum : (lam (t \ F)).toReal + (lam (F \ t)).toReal < δ := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have := (ENNReal.toReal_lt_toReal (by simp [measure_ne_top]) ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal hδpos.le] at this
  have h3 := hSb t htS
  have h4 : |μ F| ≤ |μ t| + |μ (F \ t)| + |μ (t \ F)| := by
    rw [hsF]
    have : μ (F ∩ t) + μ (F \ t) = μ t + μ (F \ t) - μ (t \ F) := by rw [hst]; ring
    rw [this]
    calc |μ t + μ (F \ t) - μ (t \ F)| ≤ |μ t + μ (F \ t)| + |μ (t \ F)| := abs_sub _ _
      _ ≤ |μ t| + |μ (F \ t)| + |μ (t \ F)| := by gcongr; exact abs_add_le _ _
  linarith

lemma tv_le (μ : Set Ω → ℝ)
    (hadd : ∀ F G, MeasurableSet F → MeasurableSet G → Disjoint F G → μ (F ∪ G) = μ F + μ G)
    (hempty : μ ∅ = 0) (θ : ℝ) (hall : ∀ F, MeasurableSet F → |μ F| ≤ θ) :
    tvNorm μ ≤ ENNReal.ofReal (2 * θ) := by
  classical
  unfold tvNorm
  refine iSup_le (fun n => iSup_le (fun F => iSup_le (fun hF => ?_)))
  obtain ⟨hFm, hFd⟩ := hF
  set sp := Finset.univ.filter (fun i : Fin n => 0 ≤ μ (F i))
  set sn := Finset.univ.filter (fun i : Fin n => ¬ 0 ≤ μ (F i))
  have hpd : ∀ s : Finset (Fin n), (↑s : Set (Fin n)).PairwiseDisjoint F :=
    fun s a _ b _ hab => hFd hab
  have hp := add_finset μ hadd hempty sp F (fun i _ => hFm i) (hpd sp)
  have hn := add_finset μ hadd hempty sn F (fun i _ => hFm i) (hpd sn)
  have hbp := hall _ (Finset.measurableSet_biUnion sp (fun i _ => hFm i))
  have hbn := hall _ (Finset.measurableSet_biUnion sn (fun i _ => hFm i))
  have hsplit : ∑ i, |μ (F i)| = ∑ i ∈ sp, μ (F i) - ∑ i ∈ sn, μ (F i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => 0 ≤ μ (F i))]
    congr 1
    · apply Finset.sum_congr rfl; intro i hi
      simp only [sp, Finset.mem_filter] at hi
      exact abs_of_nonneg hi.2
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i hi
      simp only [sn, Finset.mem_filter] at hi
      exact abs_of_neg (lt_of_not_ge hi.2)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hsplit, ← hp, ← hn]
  have := abs_le.1 hbp
  have := abs_le.1 hbn
  linarith

end Glue

section DMPart

variable {D D' : ℕ} {u : Fin D → H} {u' : Fin D' → H}

lemma tr_add_rho (X Y : H →L[ℂ] H) {k : ℕ} (A : Fin k → Fin D → Bool) :
    tr ((X + Y) * rhoG u A) = tr (X * rhoG u A) + tr (Y * rhoG u A) := by
  rw [tr_rhoG, tr_rhoG, tr_rhoG, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro r _
  rw [ContinuousLinearMap.add_apply, inner_add_right, map_add]

lemma tr_add_tau (X Y : H →L[ℂ] H) :
    tr ((X + Y) * tauU u') = tr (X * tauU u') + tr (Y * tauU u') := by
  rw [tr_tauU, tr_tauU, tr_tauU, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro r _
  rw [ContinuousLinearMap.add_apply, inner_add_right, map_add]

lemma tr_rho_nonneg (X : H →L[ℂ] H) (hX : 0 ≤ X) {k : ℕ} (A : Fin k → Fin D → Bool) :
    0 ≤ tr (X * rhoG u A) := by
  rw [tr_rhoG]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => ?_))
  have := ((nonneg_iff_isPositive X).1 hX).re_inner_nonneg_right (avec u A r)
  exact this

lemma tr_tau_nonneg (X : H →L[ℂ] H) (hX : 0 ≤ X) : 0 ≤ tr (X * tauU u') := by
  rw [tr_tauU]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => ?_))
  exact ((nonneg_iff_isPositive X).1 hX).re_inner_nonneg_right (u' r)

lemma fixP (P : H →L[ℂ] H) (hfix : ∀ i, P (u i) = u i) {k : ℕ} (A : Fin k → Fin D → Bool)
    (r : Fin k) : P (avec u A r) = avec u A r := by
  simp only [avec, map_sum, map_smul, hfix]

lemma lam_exists (N : POVM H) {k : ℕ} (A : Fin k → Fin D → Bool) :
    ∃ lam : Measure N.Ω, IsFiniteMeasure lam ∧ ∀ E, MeasurableSet E →
      (lam E).toReal = tr (N.eff E * rhoG u A) + tr (N.eff E * tauU u') := by
  classical
  choose μ hμ using fun x : H => N.sigma_additive x
  set lam : Measure N.Ω := (∑ r, ENNReal.ofReal (1 / (k * D)) • μ (avec u A r)) +
    ∑ i, ENNReal.ofReal (1 / D') • μ (u' i) with hlam
  have hval : ∀ E, MeasurableSet E →
      lam E = ENNReal.ofReal (tr (N.eff E * rhoG u A) + tr (N.eff E * tauU u')) := by
    intro E hE
    rw [hlam, Measure.add_apply, Measure.coe_finset_sum, Finset.sum_apply,
      Measure.coe_finset_sum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, hμ _ E hE]
    rw [ENNReal.ofReal_add (tr_rho_nonneg _ (N.eff_nonneg E) A) (tr_tau_nonneg _ (N.eff_nonneg E)),
      tr_rhoG, tr_tauU, Finset.mul_sum, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity)
        (re_inner_eff_nonneg N E _)),
      ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity)
        (re_inner_eff_nonneg N E _))]
    congr 1
    · apply Finset.sum_congr rfl; intro r _
      rw [ENNReal.ofReal_mul (by positivity)]
    · apply Finset.sum_congr rfl; intro r _
      rw [ENNReal.ofReal_mul (by positivity)]
  refine ⟨lam, ⟨?_⟩, ?_⟩
  · rw [hval _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top
  · intro E hE
    rw [hval E hE, ENNReal.toReal_ofReal (add_nonneg (tr_rho_nonneg _ (N.eff_nonneg E) A)
      (tr_tau_nonneg _ (N.eff_nonneg E)))]

lemma tr_eff_tau_le (N : POVM H) (hu' : Orthonormal ℂ u') (hD' : 0 < D') (F : Set N.Ω) :
    tr (N.eff F * tauU u') ≤ 1 := by
  rw [tr_tauU]
  have h : ∀ i, RCLike.re ⟪u' i, N.eff F (u' i)⟫_ℂ ≤ 1 := by
    intro i
    have := re_inner_eff_le N F (u' i)
    rw [hu'.1 i, one_pow] at this
    exact this
  calc 1 / (D' : ℝ) * ∑ i, RCLike.re ⟪u' i, N.eff F (u' i)⟫_ℂ ≤ 1 / (D' : ℝ) * ∑ _i : Fin D', 1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)
    _ = 1 := by
        have : (0 : ℝ) < D' := by exact_mod_cast hD'
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp

end DMPart

section DMPart2

variable {D D' : ℕ} {u : Fin D → H} {u' : Fin D' → H}

lemma dM_part (N : POVM H) {k : ℕ} (A : Fin k → Fin D → Bool)
    (hu' : Orthonormal ℂ u') (hD' : 0 < D')
    (P : H →L[ℂ] H) (hPa : adjoint P = P) (hPu : ∀ i, P (u i) = u i) (hPu' : ∀ i, P (u' i) = u' i)
    (O : Set (H →L[ℂ] H)) (Dop : DecodingOp O (N.toOpMeasure.restrict P).Ω) (η ε : ℝ)
    (hε : 0 ≤ ε)
    (hρ : Dop.error (N.toOpMeasure.restrict P) (rhoG u A) < ENNReal.ofReal η)
    (hτ : Dop.error (N.toOpMeasure.restrict P) (tauU u') < ENNReal.ofReal η)
    (hps : ∀ E ∈ O, |tr (E * rhoG u A) - tr (E * tauU u')| ≤ ε * tr (E * tauU u')) :
    tvNorm (probRep N.toOpMeasure (rhoG u A - tauU u')) ≤
      ENNReal.ofReal (2 * (2 * η + ε * (1 + η))) := by
  set μ := probRep N.toOpMeasure (rhoG u A - tauU u') with hμdef
  have hμ : ∀ F, μ F = tr (N.eff F * rhoG u A) - tr (N.eff F * tauU u') := by
    intro F; rw [hμdef, probRep, tr_sub_rt]
  have hadd : ∀ F G, MeasurableSet F → MeasurableSet G → Disjoint F G → μ (F ∪ G) = μ F + μ G := by
    intro F G hF hG hFG
    rw [hμ, hμ, hμ, eff_union N hF hG hFG, tr_add_rho, tr_add_tau]
    ring
  have hempty : μ ∅ = 0 := by
    rw [hμ, eff_empty, zero_mul]; simp [tr, basisOperatorTrace, basisDiagonal]
  -- support
  have hsρ : ∀ X : H →L[ℂ] H, tr ((P * X * P) * rhoG u A) = tr (X * rhoG u A) := by
    intro X
    rw [tr_rhoG, tr_rhoG]
    congr 1
    apply Finset.sum_congr rfl; intro r _
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, fixP P hPu A r,
      ← adjoint_inner_left, hPa, fixP P hPu A r]
  have hsτ : ∀ X : H →L[ℂ] H, tr ((P * X * P) * tauU u') = tr (X * tauU u') := by
    intro X
    rw [tr_tauU, tr_tauU]
    congr 1
    apply Finset.sum_congr rfl; intro r _
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hPu' r,
      ← adjoint_inner_left, hPa, hPu' r]
  -- errors on `S`
  have herr : ∀ (Z : H →L[ℂ] H), Dop.error (N.toOpMeasure.restrict P) Z < ENNReal.ofReal η →
      ∀ F ∈ Dop.S, |Dop.output Z F - tr ((P * N.eff F * P) * Z)| < η := by
    intro Z hZ F hF
    have h1 : ENNReal.ofReal |Dop.output Z F - tr ((N.toOpMeasure.restrict P).eff F * Z)| ≤
        Dop.error (N.toOpMeasure.restrict P) Z :=
      le_iSup₂ (f := fun F (_ : F ∈ Dop.S) =>
        ENNReal.ofReal |Dop.output Z F - tr ((N.toOpMeasure.restrict P).eff F * Z)|) F hF
    have h2 := lt_of_le_of_lt h1 hZ
    rw [ENNReal.ofReal_lt_ofReal_iff'] at h2
    exact h2.1
  have hout : ∀ F, |Dop.output (rhoG u A) F - Dop.output (tauU u') F| ≤
      ε * Dop.output (tauU u') F := by
    intro F
    unfold DecodingOp.output Finsupp.sum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun E hE => ?_))
    have hEO : E ∈ O := Dop.p_support F hE
    rw [← mul_sub, abs_mul, abs_of_nonneg (Dop.p_nonneg F E)]
    calc Dop.p F E * |tr (E * rhoG u A) - tr (E * tauU u')|
        ≤ Dop.p F E * (ε * tr (E * tauU u')) :=
          mul_le_mul_of_nonneg_left (hps E hEO) (Dop.p_nonneg F E)
      _ = ε * (Dop.p F E * tr (E * tauU u')) := by ring
  have hSb : ∀ F ∈ Dop.S, |μ F| ≤ 2 * η + ε * (1 + η) := by
    intro (F : Set N.Ω) hF
    have e1 := herr _ hρ F hF
    have e2 := herr _ hτ F hF
    rw [hsρ] at e1
    rw [hsτ] at e2
    have e3 := hout F
    have e4 := tr_eff_tau_le N hu' hD' F
    have e5 : Dop.output (tauU u') F ≤ 1 + η := by
      have := (abs_lt.1 e2).2; linarith
    have e6 : ε * Dop.output (tauU u') F ≤ ε * (1 + η) := mul_le_mul_of_nonneg_left e5 hε
    rw [hμ]
    have a1 := abs_lt.1 e1
    have a2 := abs_lt.1 e2
    have a3 := abs_le.1 e3
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  obtain ⟨lam, hfin, hlam⟩ := lam_exists (u := u) (u' := u') N A
  haveI := hfin
  have hlam' : ∀ E, MeasurableSet E → |μ E| ≤ (lam E).toReal := by
    intro E hE
    rw [hlam E hE, hμ]
    have h1 := tr_rho_nonneg _ (N.eff_nonneg E) A (u := u)
    have h2 := tr_tau_nonneg _ (N.eff_nonneg E) (u' := u')
    rw [abs_le]; constructor <;> linarith
  have hall := approx_bound (Ω := N.Ω) Dop.S Dop.semiAlg.1 (by exact Dop.generates)
    (by exact Dop.disjUnion) (by exact Dop.semiAlg.2) μ hadd lam hlam' _ hSb
  exact tv_le μ hadd hempty _ hall

end DMPart2

section Nested

lemma range_mono (P : ℕ → H →L[ℂ] H) (hP : IsNestedProjFamily P) {n m : ℕ} (h : n ≤ m) :
    LinearMap.range (P n : H →ₗ[ℂ] H) ≤ LinearMap.range (P m : H →ₗ[ℂ] H) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hP.2.1 _)

lemma fix_range (P : ℕ → H →L[ℂ] H) (hP : IsNestedProjFamily P) {n m : ℕ} (h : n ≤ m)
    (x : H) (hx : x ∈ LinearMap.range (P n : H →ₗ[ℂ] H)) : P m x = x := by
  obtain ⟨z, rfl⟩ := range_mono P hP h hx
  show P m (P m z) = P m z
  rw [← ContinuousLinearMap.mul_apply, (hP.1 m).isIdempotentElem]

lemma finrank_mono (P : ℕ → H →L[ℂ] H) (hP : IsNestedProjFamily P) {n m : ℕ} (h : n ≤ m) :
    Module.finrank ℂ (LinearMap.range (P n : H →ₗ[ℂ] H)) ≤
      Module.finrank ℂ (LinearMap.range (P m : H →ₗ[ℂ] H)) := by
  haveI := (hP.2.2 m).1
  exact Submodule.finrank_mono (range_mono P hP h)

end Nested

section Count

lemma jl_count (n D : ℕ) (hn : 1 ≤ n) (hD : 2 ^ n ≤ D) (c : ℝ) (hc : 0 ≤ c) (Oc : ℝ)
    (hOc : 0 ≤ Oc) (hO : Oc ≤ Real.exp (c * 2 ^ n)) (ε : ℝ) (hε : ε ^ 2 = 2400 * (c + (2 * n + 2) / 2 ^ n)) :
    ((D : ℝ) * (Oc + n)) * (2 * Real.exp (-(((D / 2 : ℕ) : ℝ) * ε ^ 2 / 300))) < 1 := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hDr : (2 : ℝ) ^ n ≤ D := by exact_mod_cast hD
  have hD2 : (2 : ℝ) ≤ D := by
    have : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  set x := (D : ℝ) / 2 ^ n with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ h2n]; linarith
  have hDx : (D : ℝ) = 2 ^ n * x := by rw [hx]; field_simp
  -- `k ≥ D/4`
  have hk : (D : ℝ) / 4 ≤ ((D / 2 : ℕ) : ℝ) := by
    have h1 : (D : ℝ) ≤ 2 * ((D / 2 : ℕ) : ℝ) + 1 := by
      have := Nat.lt_succ_iff.1 (Nat.lt_succ_of_le (Nat.le_refl D))
      have h3 : D ≤ 2 * (D / 2) + 1 := by omega
      exact_mod_cast h3
    linarith
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  -- the exponent
  have hB : (D : ℝ) * ε ^ 2 / 1200 ≤ ((D / 2 : ℕ) : ℝ) * ε ^ 2 / 300 := by
    have := mul_le_mul_of_nonneg_right hk hε2
    linarith
  have hBval : (D : ℝ) * ε ^ 2 / 1200 = 2 * c * D + 2 * (2 * n + 2) * x := by
    rw [hε, hx]; field_simp; ring
  -- bound the prefactor
  have hD_le : (D : ℝ) ≤ Real.exp (n + x - 1) := by
    rw [hDx, Real.exp_sub, Real.exp_add, mul_div_assoc]
    apply mul_le_mul _ _ (by linarith) (Real.exp_pos _).le
    · calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := by
            apply pow_le_pow_left₀ (by norm_num)
            have := Real.add_one_le_exp 1; linarith
        _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
    · rw [le_div_iff₀ (Real.exp_pos 1)]
      have h := Real.add_one_le_exp (x - 1)
      calc x * Real.exp 1 ≤ Real.exp (x - 1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos 1).le
        _ = Real.exp x := by rw [← Real.exp_add]; ring_nf
  have hn1 : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp n
  have hOn : Oc + n ≤ (n + 1) * Real.exp (c * D) := by
    have h1 : Real.exp (c * 2 ^ n) ≤ Real.exp (c * D) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hDr hc)
    have h2 : 1 ≤ Real.exp (c * D) := Real.one_le_exp (by positivity)
    nlinarith
  have hpre : (D : ℝ) * (Oc + n) * 2 ≤ Real.exp ((2 * n + 2) * x + c * D) := by
    have hOn0 : 0 ≤ Oc + n := by positivity
    calc (D : ℝ) * (Oc + n) * 2 ≤ Real.exp (n + x - 1) * ((n + 1) * Real.exp (c * D)) * 2 := by
          gcongr
      _ ≤ Real.exp (n + x - 1) * (Real.exp n * Real.exp (c * D)) * Real.exp 1 := by
          gcongr
          · have := Real.add_one_le_exp 1; linarith
      _ = Real.exp (2 * n + x + c * D) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((2 * n + 2) * x + c * D) := by
          apply Real.exp_le_exp.2
          have : (2 * n + 2) * x ≥ 2 * n + x := by nlinarith
          linarith
  calc ((D : ℝ) * (Oc + n)) * (2 * Real.exp (-(((D / 2 : ℕ) : ℝ) * ε ^ 2 / 300)))
      = (D : ℝ) * (Oc + n) * 2 * Real.exp (-(((D / 2 : ℕ) : ℝ) * ε ^ 2 / 300)) := by ring
    _ ≤ Real.exp ((2 * n + 2) * x + c * D) * Real.exp (-(((D / 2 : ℕ) : ℝ) * ε ^ 2 / 300)) :=
        mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
    _ = Real.exp ((2 * n + 2) * x + c * D - ((D / 2 : ℕ) : ℝ) * ε ^ 2 / 300) := by
        rw [← Real.exp_add]; ring_nf
    _ < 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_lt_exp.2
        have : 0 < (2 * n + 2) * x := by positivity
        have : 0 ≤ c * D := by positivity
        linarith

end Count

section Level

open JLAux

lemma nsq_coords_one {D : ℕ} {u : Fin D → H} (hu : Orthonormal ℂ u) (v : H) (hv : Pu u v = v)
    (hv1 : ‖v‖ = 1) : nsq (coords u v) = 1 := by
  rw [nsq_coords hu, ← re_inner_Pu, hv, inner_self_eq_norm_sq_to_K, hv1]
  simp

lemma level_exists (P : ℕ → H →L[ℂ] H) (hP : IsNestedProjFamily P) (Dn : ℕ → ℕ)
    (e : (n : ℕ) → Fin (Dn n) → H) (he : ∀ n, Orthonormal ℂ (e n)) (hPe : ∀ n, P n = Pu (e n))
    (hDmono : ∀ m n, m ≤ n → Dn m ≤ Dn n) (hDn : ∀ n, 2 ^ n ≤ Dn n)
    (n : ℕ) (hn : 1 ≤ n) (O : Set (H →L[ℂ] H)) (hOpos : ∀ E ∈ O, 0 ≤ E) (hOfin : O.Finite)
    (c : ℝ) (hc : 0 ≤ c) (hOc : (hOfin.toFinset.card : ℝ) ≤ Real.exp (c * 2 ^ n))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 3 / 4)
    (hεsq : ε ^ 2 = 2400 * (c + (2 * n + 2) / 2 ^ n)) :
    ∃ A : Fin (Dn n / 2) → Fin (Dn n) → Bool,
      (∀ E ∈ O, |tr (E * rhoG (e n) A) - tr (E * tauU (e n))| ≤ ε * tr (E * tauU (e n))) ∧
      (∀ m < n, tr (Pu (e m) * rhoG (e n) A) ≤ (1 + ε) * Dn m / Dn n) := by
  classical
  set D := Dn n with hDdef
  set u := e n with hudef
  set k := D / 2 with hkdef
  have hD2 : 2 ≤ D := by
    have h1 := hDn n
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hD : 0 < D := by omega
  have hk : 0 < k := by omega
  set T1 : Finset H := (hOfin.toFinset ×ˢ (Finset.univ : Finset (Fin D))).image
    (fun p => CFC.sqrt (Pu u * p.1 * Pu u) (u p.2)) with hT1
  set T2 : Finset H := (Finset.range n).biUnion (fun m => Finset.univ.image (e m)) with hT2
  set T := T1 ∪ T2 with hT
  have hcard1 : (T1.card : ℝ) ≤ hOfin.toFinset.card * D := by
    have := Finset.card_image_le (s := hOfin.toFinset ×ˢ (Finset.univ : Finset (Fin D)))
      (f := fun p => CFC.sqrt (Pu u * p.1 * Pu u) (u p.2))
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hcard2 : (T2.card : ℝ) ≤ n * D := by
    have h1 : T2.card ≤ ∑ m ∈ Finset.range n, (Finset.univ.image (e m)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ m ∈ Finset.range n, (Finset.univ.image (e m)).card ≤ ∑ _m ∈ Finset.range n, D := by
      apply Finset.sum_le_sum
      intro m hm
      calc (Finset.univ.image (e m)).card ≤ (Finset.univ : Finset (Fin (Dn m))).card :=
            Finset.card_image_le
        _ = Dn m := by simp
        _ ≤ D := hDmono m n (by simp at hm; omega)
    have h3 := h1.trans h2
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
    exact_mod_cast h3
  have hcard : (T.card : ℝ) ≤ D * (hOfin.toFinset.card + n) := by
    have := Finset.card_union_le T1 T2
    have h' : (T.card : ℝ) ≤ T1.card + T2.card := by exact_mod_cast this
    nlinarith
  have hJLc := jl_count n D hn (hDn n) c hc _ (by positivity) hOc ε hεsq
  have hTc : (T.card : ℝ) * (2 * Real.exp (-(k * ε ^ 2 / 300))) < 1 := by
    have hpos : 0 ≤ 2 * Real.exp (-(k * ε ^ 2 / 300)) := by positivity
    calc (T.card : ℝ) * (2 * Real.exp (-(k * ε ^ 2 / 300)))
        ≤ (D * (hOfin.toFinset.card + n)) * (2 * Real.exp (-(k * ε ^ 2 / 300))) :=
          mul_le_mul_of_nonneg_right hcard hpos
      _ < 1 := hJLc
  obtain ⟨A, hA⟩ := jl_exists k D T (fun v => coords u v) ε hε0 hε1 hTc
  refine ⟨A, ?_, ?_⟩
  · intro E hE
    apply pseudo (he n) hD E (hOpos E hE) hk A ε
    intro j
    apply hA
    apply Finset.mem_union_left
    rw [hT1, Finset.mem_image]
    exact ⟨(E, j), Finset.mem_product.2 ⟨hOfin.mem_toFinset.2 hE, Finset.mem_univ _⟩, rfl⟩
  · intro m hm
    have hfix : ∀ i, Pu u (e m i) = e m i := by
      intro i
      rw [hudef, ← hPe n]
      apply fix_range P hP hm.le
      exact ⟨e m i, by rw [hPe m]; exact Pu_apply_u (he m) i⟩
    have hb : ∀ i, |∑ r, Xc (coords u (e m i)) (A r) - k * nsq (coords u (e m i))| ≤
        ε * k * nsq (coords u (e m i)) := by
      intro i
      apply hA
      apply Finset.mem_union_right
      rw [hT2, Finset.mem_biUnion]
      exact ⟨m, Finset.mem_range.2 hm, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hn1 : ∀ i, nsq (coords u (e m i)) = 1 :=
      fun i => nsq_coords_one (he n) _ (hfix i) ((he m).1 i)
    rw [tr_rhoG]
    have e1 : ∀ r, RCLike.re ⟪avec u A r, Pu (e m) (avec u A r)⟫_ℂ =
        ∑ i, ‖⟪avec u A r, e m i⟫_ℂ‖ ^ 2 := by
      intro r
      have h1 : RCLike.re ⟪avec u A r, Pu (e m) (avec u A r)⟫_ℂ =
          RCLike.re ⟪Pu (e m) (avec u A r), avec u A r⟫_ℂ := by
        rw [← inner_conj_symm]; exact RCLike.conj_re _
      rw [h1, re_inner_Pu]
      apply Finset.sum_congr rfl; intro i _
      rw [norm_inner_symm]
    simp only [e1, norm_sq_inner_avec]
    rw [Finset.sum_comm]
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hsum : ∑ i, ∑ r, Xc (coords u (e m i)) (A r) ≤ ∑ _i : Fin (Dn m), (1 + ε) * k := by
      apply Finset.sum_le_sum
      intro i _
      have := (abs_le.1 (hb i)).2
      rw [hn1 i] at this
      linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc 1 / ((k : ℝ) * D) * ∑ i, ∑ r, Xc (coords u (e m i)) (A r)
        ≤ 1 / ((k : ℝ) * D) * ((Dn m : ℝ) * ((1 + ε) * k)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 + ε) * Dn m / D := by field_simp

end Level

end T6Aux

open AgainstProb T6Aux ContinuousLinearMap

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hM : AsymptoticEntropyAtMost M (fun n => (2 : ℝ) ^ (δ n * 2 ^ n))) :
    ¬ Robust M := by
  classical
  obtain ⟨P, hP, η, hη, hO⟩ := hM
  choose O hOpos hOcard hOdec using hO
  set Dn : ℕ → ℕ := fun n => Module.finrank ℂ (LinearMap.range (P n : H →ₗ[ℂ] H)) with hDn
  have hex : ∀ n, ∃ v : Fin (Dn n) → H, Orthonormal ℂ v ∧ P n = Pu v :=
    fun n => proj_onb (P n) (hP.1 n) (hP.2.2 n).1
  choose e he hPe using hex
  have hDmono : ∀ m n, m ≤ n → Dn m ≤ Dn n := fun m n h => finrank_mono P hP h
  have hDge : ∀ n, 2 ^ n ≤ Dn n := fun n => (hP.2.2 n).2
  have hDpos : ∀ n, 0 < Dn n := fun n => lt_of_lt_of_le (pow_pos (by norm_num : 0 < 2) n) (hDge n)
  -- finiteness and size of `O n`
  have hOfin : ∀ n, (O n).Finite := by
    intro n
    by_contra hinf
    have h1 : (O n).encard = ⊤ := Set.encard_eq_top_iff.2 hinf
    have h2 := hOcard n
    rw [h1] at h2
    simp at h2
  have hOc : ∀ n, ((hOfin n).toFinset.card : ℝ) ≤ Real.exp (|δ n| * 2 ^ n) := by
    intro n
    have h2 := hOcard n
    rw [(hOfin n).encard_eq_coe_toFinset_card] at h2
    have h3 : (((hOfin n).toFinset.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (δ n * 2 ^ n)) := by
      exact_mod_cast h2
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine h3.trans ?_
    calc (2 : ℝ) ^ (δ n * 2 ^ n) ≤ (2 : ℝ) ^ (|δ n| * 2 ^ n) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = Real.exp (Real.log 2 * (|δ n| * 2 ^ n)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
      _ ≤ Real.exp (|δ n| * 2 ^ n) := by
          apply Real.exp_le_exp.2
          have hl : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have : 0 ≤ |δ n| * (2 : ℝ) ^ n := by positivity
          nlinarith
  -- the JL accuracies
  set εn : ℕ → ℝ := fun n => Real.sqrt (2400 * (|δ n| + (2 * n + 2) / 2 ^ n)) with hεn
  have hεsq : ∀ n, εn n ^ 2 = 2400 * (|δ n| + (2 * n + 2) / 2 ^ n) :=
    fun n => Real.sq_sqrt (by positivity)
  have hεpos : ∀ n, 0 < εn n := fun n => Real.sqrt_pos.2 (by positivity)
  have hεt : Tendsto εn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 / 2 ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 : Tendsto (fun n : ℕ => |δ n|) atTop (𝓝 0) := by
      simpa using hδ.abs
    have h4 : Tendsto (fun n : ℕ => 2400 * (|δ n| + (2 * ((n : ℝ) ^ 1 / 2 ^ n) +
        2 * ((1 : ℝ) / 2) ^ n))) atTop (𝓝 0) := by
      have := (h3.add ((h1.const_mul 2).add (h2.const_mul 2))).const_mul 2400
      rw [show (2400 : ℝ) * (0 + (2 * 0 + 2 * 0)) = 0 by norm_num] at this
      exact this
    have h5 : Tendsto (fun n : ℕ => 2400 * (|δ n| + (2 * n + 2) / 2 ^ n)) atTop (𝓝 0) := by
      refine h4.congr (fun n => ?_)
      rw [one_div_pow, pow_one]
      field_simp
    have := (Real.continuous_sqrt.tendsto 0).comp h5
    rw [Real.sqrt_zero] at this
    exact this
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
    (hεt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  set N1 := max N0 1 with hN1
  have hlev : ∀ j : ℕ, ∃ A : Fin (Dn (j + N1) / 2) → Fin (Dn (j + N1)) → Bool,
      (∀ E ∈ O (j + N1), |tr (E * rhoG (e (j + N1)) A) - tr (E * tauU (e (j + N1)))| ≤
        εn (j + N1) * tr (E * tauU (e (j + N1)))) ∧
      (∀ m < j + N1, tr (Pu (e m) * rhoG (e (j + N1)) A) ≤
        (1 + εn (j + N1)) * Dn m / Dn (j + N1)) := by
    intro j
    have hε1 : εn (j + N1) < 1 / 10 := hN0 (j + N1) (by omega)
    exact level_exists P hP Dn e he hPe hDmono hDge (j + N1) (by omega) (O (j + N1))
      (hOpos _) (hOfin _) (|δ (j + N1)|) (abs_nonneg _) (hOc _) (εn (j + N1)) (hεpos _)
      (by linarith) (hεsq _)
  choose A hApseudo hAtest using hlev
  have hkpos : ∀ j, 0 < Dn (j + N1) / 2 := by
    intro j
    have h1 := hDge (j + N1)
    have h2 : 2 ≤ 2 ^ (j + N1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + N1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set ρ : ℕ → DensityOp H := fun j =>
    ⟨rhoG (e (j + N1)) (A j), rhoG_density (he _) (hDpos _) (hkpos j) (A j)⟩ with hρ
  set τ : ℕ → DensityOp H := fun m => ⟨tauU (e m), tauU_density (he m) (hDpos m)⟩ with hτ
  set S : Set (DensityOp H) := Set.range τ with hS
  intro hrob
  -- `d_M` goes to zero
  have hdM : ∀ j, dM M (ρ j) (τ (j + N1)) ≤
      ENNReal.ofReal (2 * η (j + N1) + εn (j + N1) * (1 + η (j + N1))) := by
    intro j
    set n := j + N1 with hn
    obtain ⟨Df, hDf⟩ := hOdec n
    have hev := (Filter.eventually_lt_of_limsup_lt (hDf (ρ j))).and
      (Filter.eventually_lt_of_limsup_lt (hDf (τ n)))
    obtain ⟨k0, hk0⟩ := hev.exists
    have hPa : adjoint (P n) = P n := isSelfAdjoint_iff'.1 (hP.1 n).isSelfAdjoint
    have hPu : ∀ i, P n (e n i) = e n i := fun i => by rw [hPe n]; exact Pu_apply_u (he n) i
    unfold dM normM
    have hbound : ∀ N ∈ M, tvNorm (probRep N.toOpMeasure ((ρ j).1 - (τ n).1)) ≤
        ENNReal.ofReal (2 * (2 * η n + εn n * (1 + η n))) := by
      intro N hN
      have hmem : N.toOpMeasure.restrict (P n) ∈ restrictSet (P n) M := ⟨N, hN, rfl⟩
      have e1 : (Df (N.toOpMeasure.restrict (P n)) k0).error (N.toOpMeasure.restrict (P n))
          (ρ j).1 < ENNReal.ofReal (η n) :=
        lt_of_le_of_lt (le_iSup₂ (f := fun N' (_ : N' ∈ restrictSet (P n) M) =>
          (Df N' k0).error N' (ρ j).1) _ hmem) hk0.1
      have e2 : (Df (N.toOpMeasure.restrict (P n)) k0).error (N.toOpMeasure.restrict (P n))
          (τ n).1 < ENNReal.ofReal (η n) :=
        lt_of_le_of_lt (le_iSup₂ (f := fun N' (_ : N' ∈ restrictSet (P n) M) =>
          (Df N' k0).error N' (τ n).1) _ hmem) hk0.2
      exact dM_part N (A j) (he n) (hDpos n) (P n) hPa hPu hPu (O n)
        (Df (N.toOpMeasure.restrict (P n)) k0) (η n) (εn n) (hεpos n).le e1 e2 (hApseudo j)
    have hsup : (⨆ N ∈ M, tvNorm (probRep N.toOpMeasure ((ρ j).1 - (τ n).1))) ≤
        ENNReal.ofReal (2 * (2 * η n + εn n * (1 + η n))) := iSup₂_le hbound
    calc (1 / 2 : ℝ≥0∞) * (⨆ N ∈ M, tvNorm (probRep N.toOpMeasure ((ρ j).1 - (τ n).1)))
        ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * (2 * η n + εn n * (1 + η n))) := by gcongr
      _ = ENNReal.ofReal (2 * η n + εn n * (1 + η n)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ENNReal.ofReal_ofNat, one_div,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hdist : Tendsto (fun j => distSet (dM M) (ρ j) S) atTop (𝓝 0) := by
    have hup : ∀ j, distSet (dM M) (ρ j) S ≤
        ENNReal.ofReal (2 * η (j + N1) + εn (j + N1) * (1 + η (j + N1))) := by
      intro j
      refine le_trans ?_ (hdM j)
      exact iInf₂_le (f := fun σ (_ : σ ∈ S) => dM M (ρ j) σ) (τ (j + N1)) ⟨j + N1, rfl⟩
    have hηs : Tendsto (fun j => η (j + N1)) atTop (𝓝 0) := hη.comp (tendsto_add_atTop_nat N1)
    have hεs : Tendsto (fun j => εn (j + N1)) atTop (𝓝 0) := hεt.comp (tendsto_add_atTop_nat N1)
    have hlim : Tendsto (fun j => 2 * η (j + N1) + εn (j + N1) * (1 + η (j + N1))) atTop (𝓝 0) := by
      have := (hηs.const_mul 2).add (hεs.mul (hηs.const_add 1))
      rw [show (2 : ℝ) * 0 + 0 * (1 + 0) = 0 by norm_num] at this
      exact this
    have hlim' := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at hlim'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun j => bot_le) hup
  have hconv := hrob S ρ hdist
  -- trace distances stay bounded below
  have hlow : ∀ j, ENNReal.ofReal (1 / 12) ≤ distSet traceDist (ρ j) S := by
    intro j
    set n := j + N1 with hn
    apply le_iInf₂
    rintro σ ⟨m, rfl⟩
    set L := max n m
    have hfixL : ∀ (p : ℕ), p ≤ L → ∀ i, Pu (e L) (e p i) = e p i := by
      intro p hp i
      rw [← hPe L]
      apply fix_range P hP hp
      exact ⟨e p i, by rw [hPe p]; exact Pu_apply_u (he p) i⟩
    have hε1 : εn n < 1 / 10 := hN0 n (by omega)
    have hcase : 6 * (Dn n / 2) ≤ 5 * Dn m ∨ tr (Pu (e m) * rhoG (e n) (A j)) ≤ 5 / 6 := by
      by_cases h6 : 6 * (Dn n / 2) ≤ 5 * Dn m
      · exact Or.inl h6
      · right
        push_neg at h6
        have hmn : m < n := by
          by_contra hmn
          push_neg at hmn
          have := hDmono n m hmn
          omega
        have ht := hAtest j m hmn
        have hDm : (5 : ℝ) * Dn m < 3 * Dn n := by
          have : 5 * Dn m < 3 * Dn n := by omega
          exact_mod_cast this
        have hDnr : (0 : ℝ) < Dn n := by exact_mod_cast hDpos n
        have hb : (1 + εn n) * Dn m / Dn n ≤ 5 / 6 := by
          rw [div_le_iff₀ hDnr]
          have h0 : (0 : ℝ) ≤ Dn m := by positivity
          nlinarith [hεpos n]
        linarith
    have hlowTN := trace_lower (he L) (he n) (hDpos n) (hkpos j) (A j) (he m) (hDpos m)
      (hfixL n (le_max_left _ _)) (hfixL m (le_max_right _ _)) hcase
    show ENNReal.ofReal (1 / 12) ≤ ENNReal.ofReal (modulusTraceNorm ((ρ j).1 - (τ m).1) / 2)
    apply ENNReal.ofReal_le_ofReal
    show 1 / 12 ≤ modulusTraceNorm (rhoG (e n) (A j) - tauU (e m)) / 2
    linarith
  have := ge_of_tendsto' hconv hlow
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 12) := ENNReal.ofReal_pos.2 (by norm_num)
  exact absurd this (not_le.2 hpos)
