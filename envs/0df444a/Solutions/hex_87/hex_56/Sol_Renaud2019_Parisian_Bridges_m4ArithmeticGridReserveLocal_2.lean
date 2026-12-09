-- Prove2me | solution 2 for Renaud2019.Parisian.Bridges.m4ArithmeticGridReserveLocal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:12:28.665833+00:00
-- url     : https://prove2.me/submissions/d46b7405-653a-4208-831b-e255a4049715

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

/-- On a left-continuous finite grid policy, at each strictly later time
up to and including the next grid node the reserve equals the current
post-payment reserve plus the new Lévy increment. -/

theorem solution (X : ℝ≥0 → ℝ) (x : ℝ) (s h : ℝ≥0) (hh : 0 < h)
    (N : ℕ) (d : Fin N → ℝ) (j : Fin N) (u : ℝ≥0) (hu : 0 < u) (huh : u ≤ h) :
    let g (i : ℕ) := s+(i:ℝ≥0)*h
    let D (t : ℝ≥0) := ∑ i : Fin N, if g i < t then d i else 0
    x+X (g j+u)-D (g j+u) = (x+X (g j)-D (g j)-d j)+(X (g j+u)-X (g j)) := by
  intro g D
  have hh' : (0:ℝ) < h := hh
  have hu' : (0:ℝ) < u := hu
  have huh' : (u:ℝ) ≤ h := huh
  have key : ∀ i : Fin N, (if g i < g j + u then d i else 0) =
      (if g i < g j then d i else 0) + (if i = j then d i else 0) := by
    intro i
    have e1 : g i < g j + u ↔ ((s:ℝ) + ((i:ℕ):ℝ)*h < s + ((j:ℕ):ℝ)*h + u) := by
      simp only [g]; rw [← NNReal.coe_lt_coe]; push_cast; rfl
    have e2 : g i < g j ↔ ((s:ℝ) + ((i:ℕ):ℝ)*h < s + ((j:ℕ):ℝ)*h) := by
      simp only [g]; rw [← NNReal.coe_lt_coe]; push_cast; rfl
    rcases lt_trichotomy (i:ℕ) j with h1 | h1 | h1
    · have hij : i ≠ j := Fin.ne_of_val_ne h1.ne
      have a : ((i:ℕ):ℝ) * h < ((j:ℕ):ℝ) * h := mul_lt_mul_of_pos_right (by exact_mod_cast h1) hh'
      rw [if_pos (e1.2 (by linarith)), if_pos (e2.2 (by linarith)), if_neg hij, add_zero]
    · have hij : i = j := Fin.ext h1
      subst hij
      rw [if_pos (e1.2 (by linarith)), if_neg (by rw [e2, not_lt]), if_pos rfl, zero_add]
    · have a : ((j:ℕ):ℝ) * h + h ≤ ((i:ℕ):ℝ) * h := by
        have : ((j:ℕ):ℝ) + 1 ≤ ((i:ℕ):ℝ) := by exact_mod_cast h1
        nlinarith
      rw [if_neg (by rw [e1, not_lt]; linarith), if_neg (by rw [e2, not_lt]; nlinarith),
        if_neg (Fin.ne_of_val_ne h1.ne'), add_zero]
  have hD : D (g j + u) = D (g j) + d j := by
    simp only [D]
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
      if_pos (Finset.mem_univ _)]
  rw [hD]; ring
#print axioms solution
