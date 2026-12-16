-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_approx_positive_max_deriv_data_away_C1splice
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:48.728922+00:00
-- url     : https://prove2.me/submissions/85cda1aa-5937-47ca-87ed-a236338745af

import Definitions.hex_59.hex_6e.Def_Chemotaxis_Paper1_WaveApproxMaximum
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Centered version of the coercive quadratic-penalty maximum theorem. -/
theorem exists_isMaxOn_sub_mul_sq_center_of_bounded
    {f : ℝ → ℝ} {A eps a x₁ : ℝ}
    (hf : Continuous f) (hA : ∀ x, |f x| ≤ A) (heps : 0 < eps) :
    ∃ x₀,
      IsMaxOn (fun x => f x - eps * (x - a) ^ 2) Set.univ x₀ ∧
      f x₁ - eps * (x₁ - a) ^ 2 ≤
        f x₀ - eps * (x₀ - a) ^ 2 := by
  let F : ℝ → ℝ := fun y => f (y + a)
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hFA : ∀ y, |F y| ≤ A := fun y => hA (y + a)
  obtain ⟨y₀, hmax, hvalue⟩ :=
    exists_isMaxOn_sub_mul_sq_of_bounded
      (f := F) (A := A) (eps := eps) (x₁ := x₁ - a) hF hFA heps
  refine ⟨y₀ + a, ?_, ?_⟩
  · rw [isMaxOn_univ_iff] at hmax ⊢
    intro x
    have hx := hmax (x - a)
    dsimp [F] at hx
    convert hx using 1 <;> ring_nf
  · dsimp [F] at hvalue
    convert hvalue using 1 <;> ring_nf
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    {f : ℝ → ℝ} {A eta x₁ X : ℝ}
    (hf : Continuous f) (hA : ∀ x, |f x| ≤ A)
    (hpos : 0 < f x₁) (heta : 0 < eta)
    (hXdiff : DifferentiableAt ℝ f X)
    (hf2 : ∀ x, x ≠ X → ContDiffAt ℝ 2 f x) :
    ∃ x₀, x₀ ≠ X ∧
      f x₁ / 2 < f x₀ ∧
      |deriv f x₀| < eta ∧
      deriv (deriv f) x₀ < eta := by
  have hApos : 0 < A :=
    lt_of_lt_of_le hpos (le_trans (le_abs_self (f x₁)) (hA x₁))
  let D : ℝ := 2 * A + x₁ ^ 2 + (x₁ - 1) ^ 2 + 2
  have hD : 0 < D := by
    dsimp [D]
    nlinarith [sq_nonneg x₁, sq_nonneg (x₁ - 1)]
  let eps : ℝ :=
    min 1
      (min (f x₁ / (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)))
        (min (eta / 2) (eta ^ 2 / (8 * D)))) / 2
  have hrefden : 0 < 2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1) := by
    positivity
  have heps : 0 < eps := by
    dsimp [eps]
    positivity
  have heps_one : eps < 1 := by
    dsimp [eps]
    have hmin : min 1
        (min (f x₁ / (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)))
          (min (eta / 2) (eta ^ 2 / (8 * D)))) ≤ 1 := min_le_left _ _
    nlinarith
  have heps_value :
      eps < f x₁ / (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)) := by
    dsimp [eps]
    have hmin : min 1
        (min (f x₁ / (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)))
          (min (eta / 2) (eta ^ 2 / (8 * D)))) ≤
        f x₁ / (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [div_pos hpos hrefden]
  have heps_eta : 2 * eps < eta := by
    dsimp [eps]
    have hmin : min 1
        (min (f x₁ / (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)))
          (min (eta / 2) (eta ^ 2 / (8 * D)))) ≤ eta / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have heps_sq : 4 * eps * D < eta ^ 2 := by
    dsimp [eps]
    have hmin : min 1
        (min (f x₁ / (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)))
          (min (eta / 2) (eta ^ 2 / (8 * D)))) ≤ eta ^ 2 / (8 * D) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_right hmin
      (show 0 ≤ 4 * D by positivity)
    field_simp [ne_of_gt hD] at hmul
    nlinarith [sq_pos_of_pos heta]
  have finish : ∀ a x₀,
      (a = 0 ∨ a = 1) → x₀ ≠ X →
      IsMaxOn (fun x => f x - eps * (x - a) ^ 2) Set.univ x₀ →
      f x₁ - eps * (x₁ - a) ^ 2 ≤
        f x₀ - eps * (x₀ - a) ^ 2 →
      f x₁ / 2 < f x₀ ∧
        |deriv f x₀| < eta ∧ deriv (deriv f) x₀ < eta := by
    intro a x₀ ha hx₀ hmax hvalue
    have ha0 : 0 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    have ha1 : a ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
    have hrefsq : (x₁ - a) ^ 2 ≤ x₁ ^ 2 + (x₁ - 1) ^ 2 := by
      rcases ha with rfl | rfl
      · nlinarith [sq_nonneg (x₁ - 1)]
      · nlinarith [sq_nonneg x₁]
    have hvalue_pos : f x₁ / 2 < f x₀ := by
      have hmul := mul_le_mul_of_nonneg_left hrefsq heps.le
      have hfrac :
          eps * (x₁ ^ 2 + (x₁ - 1) ^ 2) < f x₁ / 2 := by
        have hmul' := mul_le_mul_of_nonneg_right heps_value.le
          (show 0 ≤ x₁ ^ 2 + (x₁ - 1) ^ 2 by positivity)
        have hstrict :
            f x₁ /
                (2 * (x₁ ^ 2 + (x₁ - 1) ^ 2 + 1)) *
                (x₁ ^ 2 + (x₁ - 1) ^ 2) < f x₁ / 2 := by
          rw [div_mul_eq_mul_div]
          apply (div_lt_iff₀ hrefden).2
          nlinarith [sq_nonneg x₁, sq_nonneg (x₁ - 1)]
        exact lt_of_le_of_lt hmul' hstrict
      nlinarith [mul_nonneg heps.le (sq_nonneg (x₀ - a))]
    have hxbound : eps * (x₀ - a) ^ 2 < D := by
      have hfx₀ : f x₀ ≤ A := (le_abs_self (f x₀)).trans (hA x₀)
      have hfx₁ : -A ≤ f x₁ := neg_le_of_abs_le (hA x₁)
      have hepsref : eps * (x₁ - a) ^ 2 ≤
          x₁ ^ 2 + (x₁ - 1) ^ 2 := by
        calc
          eps * (x₁ - a) ^ 2 ≤ 1 * (x₁ - a) ^ 2 :=
            mul_le_mul_of_nonneg_right heps_one.le (sq_nonneg _)
          _ ≤ x₁ ^ 2 + (x₁ - 1) ^ 2 := by simpa using hrefsq
      dsimp [D]
      nlinarith
    have hlocal : IsLocalMax (fun x => f x - eps * (x - a) ^ 2) x₀ :=
      hmax.isLocalMax Filter.univ_mem
    have hf₀ := hf2 x₀ hx₀
    have hpen : HasDerivAt (fun x : ℝ => eps * (x - a) ^ 2)
        (2 * eps * (x₀ - a)) x₀ := by
      refine ((((hasDerivAt_id x₀).sub_const a).pow 2).const_mul eps).congr_deriv ?_
      simp only [id_eq]
      ring
    have hfirst : deriv f x₀ = 2 * eps * (x₀ - a) := by
      have hzero : deriv (fun x => f x - eps * (x - a) ^ 2) x₀ = 0 :=
        hlocal.deriv_eq_zero
      have heq : deriv (fun x => f x - eps * (x - a) ^ 2) x₀ =
          deriv f x₀ - 2 * eps * (x₀ - a) :=
        ((hf₀.differentiableAt (by norm_num)).hasDerivAt.sub hpen).deriv
      rw [heq] at hzero
      linarith
    have hpen2 : ContDiffAt ℝ 2 (fun x : ℝ => eps * (x - a) ^ 2) x₀ := by
      fun_prop
    have hsecond0 :
        iteratedDeriv 2 (fun x => f x - eps * (x - a) ^ 2) x₀ ≤ 0 :=
      iteratedDeriv2_nonpos_of_isLocalMax hlocal
        (hf₀.continuousAt.sub hpen2.continuousAt)
    have hlin :
        iteratedDeriv 2 (fun x => f x - eps * (x - a) ^ 2) x₀ =
          iteratedDeriv 2 f x₀ -
            iteratedDeriv 2 (fun x : ℝ => eps * (x - a) ^ 2) x₀ :=
      iteratedDeriv_fun_sub hf₀ hpen2
    have hpen2eq :
        iteratedDeriv 2 (fun x : ℝ => eps * (x - a) ^ 2) x₀ =
          2 * eps := by
      have hpen_all : ∀ y, HasDerivAt (fun x : ℝ => eps * (x - a) ^ 2)
          (2 * eps * (y - a)) y := by
        intro y
        refine ((((hasDerivAt_id y).sub_const a).pow 2).const_mul eps).congr_deriv ?_
        simp only [id_eq]
        ring
      have hderiv_eq : deriv (fun x : ℝ => eps * (x - a) ^ 2) =
          fun y => 2 * eps * (y - a) := by
        funext y
        exact (hpen_all y).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
        hderiv_eq]
      have hd := ((hasDerivAt_id x₀).sub_const a).const_mul (2 * eps)
      rw [mul_one] at hd
      exact hd.deriv
    have hf2eq : iteratedDeriv 2 f x₀ = deriv (deriv f) x₀ := by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hlin, hpen2eq, hf2eq] at hsecond0
    have hderiv_sq : (deriv f x₀) ^ 2 < eta ^ 2 := by
      rw [hfirst]
      calc
        (2 * eps * (x₀ - a)) ^ 2 =
            4 * eps * (eps * (x₀ - a) ^ 2) := by ring
        _ < 4 * eps * D :=
          mul_lt_mul_of_pos_left hxbound (by positivity)
        _ < eta ^ 2 := heps_sq
    have hderiv : |deriv f x₀| < eta := by
      rw [← sq_lt_sq₀ (abs_nonneg (deriv f x₀)) heta.le, sq_abs]
      exact hderiv_sq
    have hsecond : deriv (deriv f) x₀ ≤ 2 * eps := by linarith
    exact ⟨hvalue_pos, hderiv, lt_of_le_of_lt hsecond heps_eta⟩
  obtain ⟨x₀, hmax₀, hvalue₀⟩ :=
    exists_isMaxOn_sub_mul_sq_center_of_bounded
      (f := f) (A := A) (eps := eps) (a := 0) (x₁ := x₁) hf hA heps
  by_cases hx₀ : x₀ = X
  · have hlocal₀ : IsLocalMax (fun x => f x - eps * (x - 0) ^ 2) X := by
      rw [← hx₀]
      exact hmax₀.isLocalMax Filter.univ_mem
    have hpen₀ : HasDerivAt (fun x : ℝ => eps * (x - 0) ^ 2)
        (2 * eps * X) X := by
      convert (((hasDerivAt_id X).sub_const 0).pow 2).const_mul eps using 1 <;> (try rfl)
      simp only [id_eq]
      ring
    have hzero₀ : deriv (fun x => f x - eps * (x - 0) ^ 2) X = 0 :=
      hlocal₀.deriv_eq_zero
    have heq₀ : deriv (fun x => f x - eps * (x - 0) ^ 2) X =
        deriv f X - 2 * eps * X :=
      (hXdiff.hasDerivAt.sub hpen₀).deriv
    have hfX : deriv f X = 2 * eps * X := by
      rw [heq₀] at hzero₀
      linarith
    obtain ⟨x₂, hmax₂, hvalue₂⟩ :=
      exists_isMaxOn_sub_mul_sq_center_of_bounded
        (f := f) (A := A) (eps := eps) (a := 1) (x₁ := x₁) hf hA heps
    have hx₂ : x₂ ≠ X := by
      intro hx₂
      have hlocal₂ : IsLocalMax (fun x => f x - eps * (x - 1) ^ 2) X := by
        rw [← hx₂]
        exact hmax₂.isLocalMax Filter.univ_mem
      have hpen₂ : HasDerivAt (fun x : ℝ => eps * (x - 1) ^ 2)
          (2 * eps * (X - 1)) X := by
        convert (((hasDerivAt_id X).sub_const 1).pow 2).const_mul eps using 1 <;> (try rfl)
        simp only [id_eq]
        ring
      have hzero₂ : deriv (fun x => f x - eps * (x - 1) ^ 2) X = 0 :=
        hlocal₂.deriv_eq_zero
      have heq₂ : deriv (fun x => f x - eps * (x - 1) ^ 2) X =
          deriv f X - 2 * eps * (X - 1) :=
        (hXdiff.hasDerivAt.sub hpen₂).deriv
      rw [heq₂, hfX] at hzero₂
      nlinarith
    exact ⟨x₂, hx₂, finish 1 x₂ (Or.inr rfl) hx₂ hmax₂ hvalue₂⟩
  · exact ⟨x₀, hx₀, finish 0 x₀ (Or.inl rfl) hx₀ hmax₀ hvalue₀⟩
