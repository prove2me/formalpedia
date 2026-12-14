-- Prove2me | solution 1 for InfoCausalityTLM.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:44:00.528828+00:00
-- url     : https://prove2.me/submissions/ef3eddd7-c944-47cd-be40-9ef6005debd9

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
import Theorems.hex_36.hex_bc.Thm_InfoCausalityTLM_eq_A26_A27

namespace InfoCausalityTLM

open Filter
open scoped Topology

theorem probabilityA (P : Behaviour) (hP : IsNSBox P) (a x y : Fin 2) :
    (∑ b, P a b x y) = margA P a x := by
  fin_cases y
  · rfl
  · exact (hP.noSignalingA a x).symm

theorem probabilityB (P : Behaviour) (hP : IsNSBox P) (b x y : Fin 2) :
    (∑ a, P a b x y) = margB P b y := by
  fin_cases x
  · rfl
  · exact (hP.noSignalingB b y).symm

theorem margA_sum (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x = 1 := hP.normalized x 0

theorem margB_sum (P : Behaviour) (hP : IsNSBox P) (y : Fin 2) :
    ∑ b, margB P b y = 1 := by
  unfold margB
  rw [Finset.sum_comm]
  exact hP.normalized 0 y

theorem margA_nonneg (P : Behaviour) (hP : IsNSBox P) (a x : Fin 2) :
    0 ≤ margA P a x := Finset.sum_nonneg fun b _ => hP.nonneg a b x 0

theorem margB_pos (P : Behaviour) (hP : IsNSBox P) (hB : ∀ y, |corrB P y| < 1)
    (b y : Fin 2) : 0 < margB P b y := by
  have hsum := margB_sum P hP y
  have hb := abs_lt.mp (hB y)
  simp only [corrB, Fin.sum_univ_two] at hb
  norm_num [sgn] at hb
  rw [Fin.sum_univ_two] at hsum
  fin_cases b
  · change 0 < margB P 0 y
    linarith [hb.1]
  · change 0 < margB P 1 y
    linarith [hb.2]

theorem variance_pos {s : ℝ} (hs : |s| < 1) : 0 < 1 - s ^ 2 := by
  rw [← sq_abs]
  have := abs_nonneg s
  nlinarith

theorem corrA_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrA P x = (P 0 0 x y + P 0 1 x y) - (P 1 0 x y + P 1 1 x y) := by
  simp only [corrA, ← probabilityA P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrB_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrB P y = (P 0 0 x y + P 1 0 x y) - (P 0 1 x y + P 1 1 x y) := by
  simp only [corrB, ← probabilityB P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrAB_entries (P : Behaviour) (x y : Fin 2) :
    corrAB P x y = P 0 0 x y - P 0 1 x y - P 1 0 x y + P 1 1 x y := by
  have h : (1 : Fin 2) + 1 = 0 := by decide
  norm_num [corrAB, Fin.sum_univ_two, h, sgn]
  <;> ring

theorem abs_D_le_one (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (x y : Fin 2) : |D P x y| ≤ 1 := by
  have ha := variance_pos (hnd.1 x)
  have hb := variance_pos (hnd.2 y)
  have hr := mul_pos ha hb
  have hcov :
      (corrAB P x y - corrA P x * corrB P y) ^ 2 ≤
        (1 - corrA P x ^ 2) * (1 - corrB P y ^ 2) := by
    rw [corrA_entries P hP x y, corrB_entries P hP x y, corrAB_entries]
    let a := P 0 0 x y
    let b := P 0 1 x y
    let c := P 1 0 x y
    let d := P 1 1 x y
    change (a - b - c + d - (a + b - (c + d)) * (a + c - (b + d))) ^ 2 ≤
      (1 - (a + b - (c + d)) ^ 2) * (1 - (a + c - (b + d)) ^ 2)
    have hs : a + b + (c + d) = 1 := by simpa [Fin.sum_univ_two, a, b, c, d] using hP.normalized x y
    have hsum : a + b + c + d = 1 := by linarith
    have hvarianceA : 1 - (a + b - (c + d)) ^ 2 = 4 * ((a + b) * (c + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hvarianceB : 1 - (a + c - (b + d)) ^ 2 = 4 * ((a + c) * (b + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hcovariance :
        a - b - c + d - (a + b - (c + d)) * (a + c - (b + d)) = 4 * (a*d - b*c) := by
      linear_combination -(a - b - c + d) * hsum
    rw [hvarianceA, hvarianceB, hcovariance]
    have hcalc :
        (4 * ((a + b) * (c + d))) * (4 * ((a + c) * (b + d))) - (4 * (a*d - b*c)) ^ 2 =
          16 * (a*b*c + a*b*d + a*c*d + b*c*d) * (a+b+c+d) := by ring
    rw [hsum, mul_one] at hcalc
    have ha' : 0 ≤ a := hP.nonneg 0 0 x y
    have hb' : 0 ≤ b := hP.nonneg 0 1 x y
    have hc' : 0 ≤ c := hP.nonneg 1 0 x y
    have hd' : 0 ≤ d := hP.nonneg 1 1 x y
    have hn : 0 ≤ 16 * (a*b*c + a*b*d + a*c*d + b*c*d) := by positivity
    linarith
  rw [D, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 hr),
    one_mul]
  have hs := Real.sq_sqrt hr.le
  rw [← sq_abs] at hcov
  nlinarith [abs_nonneg (corrAB P x y - corrA P x * corrB P y), Real.sqrt_nonneg
    ((1 - corrA P x ^ 2) * (1 - corrB P y ^ 2))]

end InfoCausalityTLM

namespace InfoCausalityTLM

private theorem bound_angle_sum (x y : ℝ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (h : 0 ≤ Real.cos x + Real.cos y) : |x| + |y| ≤ Real.pi := by
  by_contra! hbad
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hx' : Real.pi - |x| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hy' : |y| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hy0, hy⟩
  have hlt : Real.pi - |x| < |y| := by linarith
  have hc := Real.strictAntiOn_cos hx' hy' hlt
  rw [Real.cos_abs, Real.cos_sub, Real.cos_pi, Real.sin_pi, zero_mul, add_zero, Real.cos_abs] at hc
  linarith

/-- Landau's criterion in angular form, including all four placements of the minus sign. -/
theorem arcsin_bounds_of_landau
    (a b c d : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (h : |a*c-b*d| ≤ Real.sqrt (1-a^2)*Real.sqrt (1-c^2) +
      Real.sqrt (1-b^2)*Real.sqrt (1-d^2)) :
    let A := Real.arcsin a
    let B := Real.arcsin b
    let C := Real.arcsin c
    let D := Real.arcsin d
    |A+B+C-D| ≤ Real.pi ∧ |A+B+D-C| ≤ Real.pi ∧
      |A+C+D-B| ≤ Real.pi ∧ |B+C+D-A| ≤ Real.pi := by
  let A := Real.arcsin a
  let B := Real.arcsin b
  let C := Real.arcsin c
  let D := Real.arcsin d
  change |A+B+C-D| ≤ Real.pi ∧ |A+B+D-C| ≤ Real.pi ∧
      |A+C+D-B| ≤ Real.pi ∧ |B+C+D-A| ≤ Real.pi
  have habs (r : ℝ) : |Real.arcsin r| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin r, Real.arcsin_le_pi_div_two r⟩
  have hsin (r : ℝ) (hr : |r| ≤ 1) : Real.sin (Real.arcsin r) = r :=
    Real.sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2
  have hcos (r : ℝ) : Real.cos (Real.arcsin r) = Real.sqrt (1-r^2) :=
    Real.cos_arcsin r
  have hang₀ : |A+C| + |B-D| ≤ Real.pi := by
    apply bound_angle_sum
    · exact (abs_add_le A C).trans (by linarith [habs a, habs c])
    · rw [sub_eq_add_neg]
      refine (abs_add_le B (-D)).trans ?_
      rw [abs_neg]
      linarith [habs b, habs d]
    · simp only [A,B,C,D, Real.cos_add, Real.cos_sub, hcos, hsin _ ha, hsin _ hb,
        hsin _ hc, hsin _ hd]
      have h' := (le_abs_self (a*c-b*d)).trans h
      linarith
  have hang₁ : |B+D| + |A-C| ≤ Real.pi := by
    apply bound_angle_sum
    · exact (abs_add_le B D).trans (by linarith [habs b, habs d])
    · rw [sub_eq_add_neg]
      refine (abs_add_le A (-C)).trans ?_
      rw [abs_neg]
      linarith [habs a, habs c]
    · simp only [A,B,C,D, Real.cos_add, Real.cos_sub, hcos, hsin _ ha, hsin _ hb,
        hsin _ hc, hsin _ hd]
      have h' := (neg_le_neg h).trans (neg_abs_le (a*c-b*d))
      linarith
  have hsub (x y : ℝ) : |x-y| ≤ |x| + |y| := by
    simpa [sub_eq_add_neg] using abs_add_le x (-y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show A+B+C-D = (A+C)+(B-D) by ring]
    exact (abs_add_le _ _).trans hang₀
  · rw [show A+B+D-C = (B+D)+(A-C) by ring]
    exact (abs_add_le _ _).trans hang₁
  · rw [show A+C+D-B = (A+C)-(B-D) by ring]
    exact (hsub _ _).trans hang₀
  · rw [show B+C+D-A = (B+D)-(A-C) by ring]
    exact (hsub _ _).trans hang₁

end InfoCausalityTLM

namespace InfoCausalityTLM

theorem _root_.solution (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (hGIC : ParityGIC P) : TLMCriterion P := by
  have h := (eq_A26_A27 P hP hnd).2 hGIC
  have ⟨h11,h10,h01,h00⟩ := arcsin_bounds_of_landau
    (D P 0 0) (D P 0 1) (D P 1 0) (D P 1 1)
    (abs_D_le_one P hP hnd 0 0) (abs_D_le_one P hP hnd 0 1)
    (abs_D_le_one P hP hnd 1 0) (abs_D_le_one P hP hnd 1 1) h
  let hsum := fun (x y : Fin 2) =>
    |(∑ i, ∑ j, Real.arcsin (D P i j)) - 2 * Real.arcsin (D P x y)| ≤ Real.pi
  have h00' : hsum 0 0 := by
    dsimp [hsum]
    simp only [Fin.sum_univ_two]
    convert h00 using 2 <;> ring
  have h01' : hsum 0 1 := by
    dsimp [hsum]
    simp only [Fin.sum_univ_two]
    convert h01 using 2 <;> ring
  have h10' : hsum 1 0 := by
    dsimp [hsum]
    simp only [Fin.sum_univ_two]
    convert h10 using 2 <;> ring
  have h11' : hsum 1 1 := by
    dsimp [hsum]
    simp only [Fin.sum_univ_two]
    convert h11 using 2 <;> ring
  intro x y
  change hsum x y
  fin_cases x <;> fin_cases y <;> assumption

end InfoCausalityTLM

