-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ArithmeticGridReserveLocal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:53.756907+00:00
-- url     : https://prove2.me/submissions/dc9e08da-cc4b-44f5-8067-d52a07c8a7c6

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
  dsimp only
  let g (i : ℕ) := s+(i:ℝ≥0)*h
  let D (t : ℝ≥0) := ∑ i : Fin N, if g i < t then d i else 0
  have hg : StrictMono g := fun i k hk =>
    add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hk) hh) _
  have hn : g ((j:ℕ)+1) = g j+h := by
    change s+(((j:ℕ)+1:ℕ):ℝ≥0)*h = (s+((j:ℕ):ℝ≥0)*h)+h
    push_cast
    rw [add_mul,one_mul,add_assoc]
  have hD : D (g j+u) = D (g j)+d j := by
    let C (i : Fin N) := if i=j then d i else 0
    have H (i : Fin N) : (if g i < g j+u then d i else 0) =
        (if g i < g j then d i else 0)+C i := by
      rcases lt_trichotomy (i:ℕ) j with h | h | h
      · have h1 := hg h
        have h2 : g i < g j+u := h1.trans_le le_self_add
        have hne : i ≠ j := fun he => h.ne (congrArg Fin.val he)
        simp [h1,h2,C,hne]
      · have he : i = j := Fin.ext h
        subst i
        simp [C,hu]
      · have h1 : g j < g i := hg h
        have h2 : ¬g i < g j+u := not_lt_of_ge
          ((add_le_add_right huh _).trans (hn ▸ hg.monotone (Nat.succ_le_of_lt h)))
        have hne : i ≠ j := fun he => h.ne (congrArg Fin.val he).symm
        simp [h1.not_gt,h2,C,hne]
    unfold D
    simp_rw [H,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [C]
    · intro i _ hi
      simp [C,hi]
    · simp
  change x + X (g j+u) - D (g j+u) = (x+X (g j)-D (g j))-d j+(X (g j+u)-X (g j))
  rw [hD]
  ring
