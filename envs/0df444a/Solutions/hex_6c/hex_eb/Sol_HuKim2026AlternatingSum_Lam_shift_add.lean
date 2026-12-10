-- Prove2me | solution 1 for HuKim2026AlternatingSum.Lam_shift_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:08:49.905337+00:00
-- url     : https://prove2.me/submissions/a59eae57-b747-4350-8bba-b40fe4c3bd23

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib
open HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem solution (f : ℚ[X]) : Lam (shift f) + Lam f = 2 * f.eval 0 := by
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
  have hS : ∀ (k : ℕ) (x : ℚ) (g : ℚ[X]), eval x (delta^[k] (shift g)) = eval (x+1) (delta^[k] g) := by
    intro k
    induction k with
    | zero => intro x g; simp [shift, eval_comp]
    | succ k ih => intro x g; rw [hE, hE, ih, ih]
  have hdeg : (shift f).natDegree = f.natDegree := by
    have h1 : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
    simp [shift, natDegree_comp, h1]
  set N := f.natDegree + 1 with hNdef
  have hsum : Lam (shift f) + Lam f =
      ∑ k ∈ range N, ((-1/2:ℚ)^k * eval 1 (delta^[k] f) + (-1/2:ℚ)^k * eval 0 (delta^[k] f)) := by
    simp only [Lam, avgInv, hdeg, eval_finset_sum, eval_mul, eval_C, hS, ← Finset.sum_add_distrib]
    norm_num [hNdef]
  rw [hsum]
  have hterm : ∀ k ∈ range N, ((-1/2:ℚ)^k * eval 1 (delta^[k] f) + (-1/2:ℚ)^k * eval 0 (delta^[k] f)) =
      2 * ((-1/2:ℚ)^k * eval 0 (delta^[k] f) - (-1/2:ℚ)^(k+1) * eval 0 (delta^[k+1] f)) := by
    intro k _
    rw [hE]; norm_num; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub']
  rw [hZ f N (by omega)]; simp


