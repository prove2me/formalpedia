-- Prove2me | solution 1 for ssc_ham_choose_bound
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:49.392285+00:00
-- url     : https://prove2.me/submissions/e75fb5c0-994c-4f3f-bebe-fd28eca6da6f

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Ssc Ssc.HamCuts

theorem solution (n ell : ℕ) (pos : 0<ell) (upper : ell≤n) :
    (n.choose ell : ℝ) ≤ (Real.exp 1 * n / ell)^ell := by
  let x : ℝ := ell/n
  have ln : (0:ℝ)<(ell:ℝ) := by exact_mod_cast pos
  have nn : (0:ℝ)<(n:ℝ) := by exact_mod_cast pos.trans_le upper
  have xp : 0<x := div_pos ln nn
  have term := Finset.single_le_sum (f:=fun j : ℕ => x^j * (1:ℝ)^(n-j) * (n.choose j : ℝ))
    (fun j _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le upper))
  rw [←add_pow] at term
  simp only [one_pow,mul_one] at term
  have upperExp : (x+1)^n ≤ (Real.exp 1)^ell := by
    calc
      _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = _ := by rw [←Real.exp_nat_mul,←Real.exp_nat_mul]; congr 1; dsimp [x]; field_simp
  have eq : Real.exp 1*n/ell=Real.exp 1/x := by dsimp [x]; field_simp
  rw [eq,div_pow]
  apply (le_div_iff₀ (pow_pos xp _)).mpr
  rw [mul_comm (n.choose ell : ℝ)]
  exact term.trans upperExp
