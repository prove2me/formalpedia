-- Prove2me | solution 1 for LefebvreVariations.mandelbrot_real_slice
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T15:58:36.23312+00:00
-- url     : https://prove2.me/submissions/82670064-79ac-4017-807c-1c55312d5e22

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

set_option autoImplicit false

open Topology Set Function Filter Bornology Metric

namespace MandAux

/-- The real orbit of `0` under `x ↦ x² + c`. -/
def orb (c : ℝ) (k : ℕ) : ℝ := (fun x : ℝ => x ^ 2 + c)^[k] 0

theorem orb_zero (c : ℝ) : orb c 0 = 0 := rfl

theorem orb_succ (c : ℝ) (k : ℕ) : orb c (k + 1) = orb c k ^ 2 + c := by
  unfold orb
  rw [Function.iterate_succ_apply']

theorem complex_orb (c : ℝ) (k : ℕ) :
    (fun z : ℂ => z ^ 2 + (c : ℂ))^[k] 0 = ((orb c k : ℝ) : ℂ) := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, orb_succ]
    push_cast
    rfl

/-- Membership in the Mandelbrot set for a real parameter, in terms of the real orbit. -/
theorem mem_iff (c : ℝ) :
    (c : ℂ) ∈ Mandelbrot.mandelbrotSet ↔ ¬ Tendsto (fun k => |orb c k|) atTop atTop := by
  show ¬ Tendsto (fun k ↦ (fun z : ℂ ↦ z ^ 2 + (c : ℂ))^[k] 0) atTop (cobounded ℂ) ↔ _
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h : (fun k => ‖(fun z : ℂ ↦ z ^ 2 + (c : ℂ))^[k] 0‖) = fun k => |orb c k| := by
    funext k
    rw [complex_orb, Complex.norm_real, Real.norm_eq_abs]
  rw [h]

theorem bounded_of_mem {c : ℝ} (h1 : -2 ≤ c) (h2 : c ≤ 1 / 4) : ∀ k, |orb c k| ≤ 2 := by
  by_cases hc : c ≤ 0
  · have key : ∀ k, |orb c k| ≤ -c := by
      intro k
      induction k with
      | zero => rw [orb_zero, abs_zero]; linarith
      | succ k ih =>
        rw [orb_succ, abs_le]
        obtain ⟨l, u⟩ := abs_le.1 ih
        constructor
        · nlinarith [sq_nonneg (orb c k)]
        · nlinarith [sq_nonneg (orb c k)]
    exact fun k => (key k).trans (by linarith)
  · have hc0 : 0 < c := not_le.1 hc
    have key : ∀ k, 0 ≤ orb c k ∧ orb c k ≤ 1 / 2 := by
      intro k
      induction k with
      | zero => rw [orb_zero]; norm_num
      | succ k ih =>
        rw [orb_succ]
        obtain ⟨l, u⟩ := ih
        constructor
        · positivity
        · nlinarith
    intro k
    rw [abs_of_nonneg (key k).1]
    linarith [(key k).2]

theorem escape_of_gt {c : ℝ} (h : 1 / 4 < c) : Tendsto (fun k => |orb c k|) atTop atTop := by
  have hδ : 0 < c - 1 / 4 := by linarith
  have key : ∀ k : ℕ, (k : ℝ) * (c - 1 / 4) ≤ orb c k := by
    intro k
    induction k with
    | zero => simp [orb_zero]
    | succ k ih =>
      rw [orb_succ]
      push_cast
      nlinarith [sq_nonneg (orb c k - 1 / 2)]
  have ht : Tendsto (fun k => orb c k) atTop atTop :=
    tendsto_atTop_mono key (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  exact tendsto_abs_atTop_atTop.comp ht

theorem escape_of_lt {c : ℝ} (h : c < -2) : Tendsto (fun k => |orb c k|) atTop atTop := by
  have hδ : 0 < c * (c + 2) := by nlinarith
  have key : ∀ k : ℕ, -c + (k : ℝ) * (c * (c + 2)) ≤ orb c (k + 2) := by
    intro k
    induction k with
    | zero =>
      rw [orb_succ, orb_succ, orb_zero]
      norm_num
      nlinarith
    | succ k ih =>
      rw [orb_succ]
      push_cast
      have hk : (0 : ℝ) ≤ (k : ℝ) * (c * (c + 2)) := by positivity
      have hx : -c ≤ orb c (k + 2) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ orb c (k + 2) + -c - 1)]
  have ht : Tendsto (fun k => orb c (k + 2)) atTop atTop := by
    refine tendsto_atTop_mono key ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  have ht' : Tendsto (fun k => orb c k) atTop atTop := (tendsto_add_atTop_iff_nat 2).1 ht
  exact tendsto_abs_atTop_atTop.comp ht'

end MandAux

open MandAux in
theorem solution :
    {x : ℝ | (x : ℂ) ∈ Mandelbrot.mandelbrotSet} = Set.Icc (-2 : ℝ) (1 / 4) := by
  ext c
  rw [Set.mem_ofPred_eq, mem_iff, Set.mem_Icc]
  constructor
  · intro h
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    rcases hcon with hlt | hgt
    · exact h (escape_of_lt hlt)
    · exact h (escape_of_gt hgt)
  · rintro ⟨h1, h2⟩ ht
    obtain ⟨k, hk⟩ := (ht.eventually (eventually_ge_atTop (3 : ℝ))).exists
    have := bounded_of_mem h1 h2 k
    linarith

