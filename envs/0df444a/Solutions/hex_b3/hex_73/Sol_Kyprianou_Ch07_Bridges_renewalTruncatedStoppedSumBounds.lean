-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.renewalTruncatedStoppedSumBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:54:54.323116+00:00
-- url     : https://prove2.me/submissions/7d71f1d9-a445-486a-a05b-597213c349d1

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (z : Nat → Real) (hz : ∀ n, 0≤z n) (t : Real) (ht : 0<t) :
    let S (n : Nat) := ∑ k ∈ Finset.range n, z k
    let C (n : Nat) := ∑ k ∈ Finset.range n, if S k≤t then min (z k) t else 0
    ∀ n : Nat, min (S n) t≤C n ∧ C n≤2*t ∧ (S n≤t → C n=S n) := by
  dsimp only
  let S (n : Nat) := ∑ k ∈ Finset.range n,z k
  let C (n : Nat) := ∑ k ∈ Finset.range n,if S k≤t then min (z k) t else 0
  have hS (n : Nat) : S (n+1)=S n+z n := Finset.sum_range_succ _ _
  have hC (n : Nat) : C (n+1)=C n+(if S n≤t then min (z n) t else 0) :=
    Finset.sum_range_succ _ _
  have h0 (n : Nat) : 0≤S n := Finset.sum_nonneg fun i _ => hz i
  change ∀ n : Nat,min (S n) t≤C n ∧ C n≤2*t ∧ (S n≤t → C n=S n)
  intro n
  induction n with
  | zero =>
    have eS : S 0=0 := by simp [S]
    have eC : C 0=0 := by simp [C]
    rw [eS,eC,min_eq_left ht.le]
    exact ⟨le_rfl,by linarith,fun _ => rfl⟩
  | succ n ih =>
    rw [hS,hC]
    by_cases h : S n≤t
    · rw [if_pos h,ih.2.2 h]
      refine ⟨?_,?_,?_⟩
      · by_cases h' : z n≤t
        · rw [min_eq_left h']
          exact min_le_left _ _
        · rw [min_eq_right (le_of_not_ge h')]
          exact (min_le_right _ _).trans (by linarith [h0 n])
      · linarith [min_le_right (z n) t]
      · intro h'
        have hz' : z n≤t := by linarith [h0 n]
        rw [min_eq_left hz']
    · rw [if_neg h,add_zero]
      have h' : t≤S n := le_of_not_ge h
      have hs : t≤S n+z n := h'.trans (le_add_of_nonneg_right (hz n))
      rw [min_eq_right hs]
      have hh := ih.1
      rw [min_eq_right h'] at hh
      exact ⟨hh,ih.2.1,fun h'' => False.elim (h (h''.trans' (le_add_of_nonneg_right (hz n))))⟩
