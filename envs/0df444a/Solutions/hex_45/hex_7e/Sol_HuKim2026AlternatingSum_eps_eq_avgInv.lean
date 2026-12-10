-- Prove2me | solution 1 for HuKim2026AlternatingSum.eps_eq_avgInv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:10:57.024935+00:00
-- url     : https://prove2.me/submissions/3fbaed33-389d-4079-b6ef-43689b006b5e

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib
open HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem solution (a : ℚ) (h : ℚ[X]) : eps a h = (avgInv h).eval a := by
  have hE : ∀ (k : ℕ) (x : ℚ) (g : ℚ[X]), eval x (delta^[k+1] g) =
      eval (x+1) (delta^[k] g) - eval x (delta^[k] g) := by
    intro k x g
    rw [Function.iterate_succ_apply']
    simp [delta, shift, eval_comp]
  have hev : ∀ (k : ℕ) (g : ℚ[X]), (delta^[k] g).eval = (fwdDiff (1:ℚ))^[k] g.eval := by
    intro k g
    induction k with
    | zero => rfl
    | succ k ih =>
      funext x
      rw [hE, Function.iterate_succ_apply', ← ih]
      simp [fwdDiff]
  have hZ : ∀ (g : ℚ[X]) (k : ℕ), g.natDegree < k → delta^[k] g = 0 := by
    intro g k hk
    apply Polynomial.funext; intro x
    have := congrFun (hev k g) x
    rw [eval_zero, this, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk]; rfl
  have hex : ∀ (f : ℚ[X]) (x : ℚ), (avgInv f).eval x + (avgInv f).eval (x + 1) = 2 * f.eval x := by
    intro f x
    simp only [avgInv, eval_finset_sum, eval_mul, eval_C, ← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ range (f.natDegree + 1), ((-1/2:ℚ)^k * eval x (delta^[k] f) + (-1/2:ℚ)^k * eval (x+1) (delta^[k] f)) =
        2 * ((-1/2:ℚ)^k * eval x (delta^[k] f) - (-1/2:ℚ)^(k+1) * eval x (delta^[k+1] f)) := by
      intro k _
      rw [hE]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub']
    rw [hZ f (f.natDegree + 1) (by omega)]; simp
  have huniq : ∀ (f g : ℚ[X]), (∀ x : ℚ, g.eval x + g.eval (x + 1) = 2 * f.eval x) → avgInv f = g := by
    intro f g hg
    set d := g - avgInv f with hd
    have hd1 : ∀ x : ℚ, d.eval x + d.eval (x + 1) = 0 := by
      intro x; simp only [hd, eval_sub]; linarith [hg x, hex f x]
    have hd2 : ∀ n : ℕ, d.eval (2 * (n : ℚ)) = d.eval 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have a1 := hd1 (2 * (n : ℚ)); have a2 := hd1 (2 * (n : ℚ) + 1)
        push_cast
        rw [show 2 * ((n : ℚ) + 1) = 2 * (n : ℚ) + 1 + 1 by ring]
        linarith
    have hp : d - C (d.eval 0) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * (n : ℚ))
      · intro a b hab; simpa using hab
      · intro n; simp [hd2 n]
    have hc : d = C (d.eval 0) := sub_eq_zero.mp hp
    have h0 := hd1 0
    rw [hc] at h0; simp at h0
    have : d = 0 := by rw [hc, h0, C_0]
    rw [hd] at this; exact (sub_eq_zero.mp this).symm
  have hadd : ∀ f g : ℚ[X], avgInv (f + g) = avgInv f + avgInv g := by
    intro f g; apply huniq; intro x; simp only [eval_add]; linarith [hex f x, hex g x]
  have hsm : ∀ (c : ℚ) (f : ℚ[X]), avgInv (C c * f) = C c * avgInv f := by
    intro c f; apply huniq; intro x; simp only [eval_mul, eval_C]; have := hex f x; linear_combination c * this
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [hadd, eval_add, ← hp, ← hq]; unfold eps
    exact Polynomial.sum_add_index _ _ _ (by intro i; simp) (by intro i c1 c2; ring)
  | monomial n c =>
    unfold eps; rw [Polynomial.sum_monomial_index _ _ (by simp), ← C_mul_X_pow_eq_monomial, hsm]
    simp [euler]


