-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:59.394999+00:00
-- url     : https://prove2.me/submissions/ba5914b5-5d23-4d8c-91e4-ece3b4295e32

import Mathlib
import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias

set_option autoImplicit false
open Finset

namespace T2Frame
open NetworkEquilibriumCLS.LinearNash

theorem sum_sum_single {n : ℕ} (f : Fin n → Fin n → ℤ) (q : Fin n)
    (h : ∀ i j, i ≠ q → j ≠ q → f i j = 0) (hqq : f q q = 0) :
    ∑ i, ∑ j, f i j = ∑ r, (f q r + f r q) := by
  rw [Fintype.sum_eq_add_sum_compl q, Finset.sum_add_distrib]
  congr 1
  have : ∀ i ∈ ({q}ᶜ : Finset (Fin n)), ∑ j, f i j = f i q := by
    intro i hi
    rw [Fintype.sum_eq_add_sum_compl q]
    simp only [Finset.mem_compl, Finset.mem_singleton] at hi
    rw [Finset.sum_eq_zero (fun j hj => h i j hi (by simpa using hj)), add_zero]
  rw [Finset.sum_congr rfl this, Fintype.sum_eq_add_sum_compl q (fun i => f i q), hqq, zero_add]

theorem cutValue_flip {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool) (q : Fin n) :
    (cutValue w (Function.update b q (!(b q))) : ℤ) - cutValue w b =
      ∑ r, (if b r = b q then (symW w q r : ℤ) else -(symW w q r : ℤ)) := by
  set b' := Function.update b q (!(b q))
  have e : ∀ c : Fin n → Bool, (cutValue w c : ℤ) =
      ∑ i, ∑ j, (if i < j ∧ c i ≠ c j then (w i j : ℤ) else 0) := by
    intro c; unfold cutValue; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j <;> by_cases h2 : c i ≠ c j <;> simp [h1, h2]
  rw [e, e, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [sum_sum_single _ q]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hb'q : b' q = !(b q) := by simp [b']
    rcases lt_trichotomy q r with h | h | h
    · have hr : b' r = b r := by simp [b', Function.update_of_ne h.ne']
      simp only [hb'q, hr, symW, h, if_true, not_lt.mpr h.le, false_and, if_false, true_and]
      cases b q <;> cases b r <;> simp
    · subst h; simp [symW]
    · have hr : b' r = b r := by simp [b', Function.update_of_ne h.ne]
      simp only [hb'q, hr, symW, h, if_true, not_lt.mpr h.le, false_and, if_false, true_and]
      cases b q <;> cases b r <;> simp
  · intro i j hi hj
    have h1 : b' i = b i := by simp [b', Function.update_of_ne hi]
    have h2 : b' j = b j := by simp [b', Function.update_of_ne hj]
    simp [h1, h2]
  · simp

/-- Per-vertex form of local optimality: no vertex has more (symmetric) weight to neighbours on
its own side than to neighbours on the other side. -/
theorem localMaxCut_iff {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool) :
    LocalMaxCut w b ↔ ∀ q, ∑ r ∈ univ.filter (fun r => b r = b q), symW w q r ≤
      ∑ r ∈ univ.filter (fun r => b r ≠ b q), symW w q r := by
  have key : ∀ q, (∑ r, (if b r = b q then (symW w q r : ℤ) else -(symW w q r : ℤ))) =
      (∑ r ∈ univ.filter (fun r => b r = b q), (symW w q r : ℤ)) -
      ∑ r ∈ univ.filter (fun r => b r ≠ b q), (symW w q r : ℤ) := by
    intro q
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : b r = b q <;> simp [h]
  constructor
  · intro h q
    have := cutValue_flip w b q
    rw [key] at this
    have h1 := h q
    have : ((∑ r ∈ univ.filter (fun r => b r = b q), symW w q r : ℕ) : ℤ) ≤
        ((∑ r ∈ univ.filter (fun r => b r ≠ b q), symW w q r : ℕ) : ℤ) := by
      push_cast; zify at h1; linarith
    exact_mod_cast this
  · intro h q
    have := cutValue_flip w b q
    rw [key] at this
    have h1 := h q
    zify at h1
    have : (cutValue w (Function.update b q (!(b q))) : ℤ) ≤ cutValue w b := by linarith
    exact_mod_cast this


/-- **Dominance.** At a local optimum, if the neighbours of `q` in `S` that lie on side `!c`
outweigh, by more than the total weight of all neighbours outside `S`, those in `S` on side `c`,
then `q` lies on side `c`. -/
theorem dominated0 {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool) (hb : LocalMaxCut w b)
    (q : Fin n) (S : Finset (Fin n)) (c : Bool)
    (hdom : (∑ r ∈ S.filter (fun r => b r = c), symW w q r) +
        (∑ r ∈ Sᶜ, symW w q r) < ∑ r ∈ S.filter (fun r => b r = !c), symW w q r) :
    b q = c := by
  by_contra hne
  have hq : b q = !c := by cases h : b q <;> cases c <;> simp_all
  have h1 := (localMaxCut_iff w b).1 hb q
  rw [hq] at h1
  have hA : ∑ r ∈ S.filter (fun r => b r = !c), symW w q r ≤
      ∑ r ∈ univ.filter (fun r => b r = !c), symW w q r :=
    Finset.sum_le_sum_of_subset (fun r hr => by simp at hr ⊢; exact hr.2)
  have hB : ∑ r ∈ univ.filter (fun r => b r ≠ !c), symW w q r ≤
      (∑ r ∈ S.filter (fun r => b r = c), symW w q r) + ∑ r ∈ Sᶜ, symW w q r := by
    have : univ.filter (fun r => b r ≠ !c) ⊆ S.filter (fun r => b r = c) ∪ Sᶜ := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_cases hs : r ∈ S
      · exact Finset.mem_union_left _ (by simp [hs]; cases h : b r <;> cases c <;> simp_all)
      · exact Finset.mem_union_right _ (by simpa using hs)
    refine (Finset.sum_le_sum_of_subset this).trans ?_
    rw [Finset.sum_union (Finset.disjoint_left.2 fun r h1 h2 => by simp at h1 h2; exact h2 h1.1)]
  omega

end T2Frame

open NetworkEquilibriumCLS.LinearNash in
theorem solution {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : LocalMaxCut w b)
    (q : Fin n) (S : Finset (Fin n)) (c : Bool)
    (hdom : (∑ r ∈ S.filter (fun r => b r = c), symW w q r) +
        (∑ r ∈ Sᶜ, symW w q r) < ∑ r ∈ S.filter (fun r => b r = !c), symW w q r) :
    b q = c :=
  T2Frame.dominated0 w b hb q S c hdom
