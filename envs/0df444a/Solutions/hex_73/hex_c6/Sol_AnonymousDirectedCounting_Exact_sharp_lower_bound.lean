-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.sharp_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:43:18.923056+00:00
-- url     : https://prove2.me/submissions/80e5cd56-201a-4679-9e11-6d6de184b483

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Theorems.hex_ff.hex_c1.Thm_AnonymousDirectedCounting_Exact_all_leaders_path_vistas
import Theorems.hex_66.hex_12.Thm_AnonymousDirectedCounting_Exact_single_leader_path_vistas
import Theorems.hex_ae.hex_09.Thm_AnonymousDirectedCounting_Exact_matching_leader_vistas
set_option autoImplicit false
universe u
namespace AnonymousDirectedCounting.Exact
namespace GlueLower
open scoped Classical
noncomputable def decodeCell {S : Type u} (A : Protocol S) (ell : ℕ) : (t : ℕ) → History t → Cell S
  | 0, h => (A.initial h, none)
  | t + 1, h =>
    let p : History t × ℕ × Multiset (History t) := h
    if (decodeCell A ell t p.1).2.isSome then decodeCell A ell t p.1
    else
      (A.update ell (decodeCell A ell t p.1).1
          (p.2.2.filterMap (fun u =>
            if (decodeCell A ell t u).2.isSome then none else some (decodeCell A ell t u).1)) p.2.1,
        A.output (A.update ell (decodeCell A ell t p.1).1
          (p.2.2.filterMap (fun u =>
            if (decodeCell A ell t u).2.isSome then none else some (decodeCell A ell t u).1)) p.2.1)
          ell)
theorem filterMap_replicate {α β : Type*} (f : α → Option β) (k : ℕ) (a : α) :
    (Multiset.replicate k a).filterMap f =
      match f a with
      | none => 0
      | some b => Multiset.replicate k b := by
  induction k with
  | zero => cases h : f a <;> simp
  | succ k ih =>
    rw [Multiset.replicate_succ]
    cases h : f a with
    | none => rw [Multiset.filterMap_cons_none _ _ h, ih, h]
    | some b =>
      rw [Multiset.filterMap_cons_some _ _ _ h, ih, h]
      exact (Multiset.replicate_succ b k).symm
theorem filterMap_sum {α β : Type*} {m : ℕ} (f : α → Option β) (s : Finset (Fin m))
    (g : Fin m → Multiset α) :
    (∑ y ∈ s, g y).filterMap f = ∑ y ∈ s, (g y).filterMap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filterMap_add, ih]
theorem execution_eq_decode {S : Type u} (A : Protocol S) {n : ℕ} (G : NetworkModel n) :
    ∀ (t : ℕ) (x : Fin n), execution A G t x = decodeCell A G.leaders.card t (history G t x) := by
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    have hold : execution A G t = fun y => decodeCell A G.leaders.card t (history G t y) := funext ih
    have hrec : received G (t + 1) (execution A G t) x =
        (∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (history G t y)).filterMap
          (fun u => if (decodeCell A G.leaders.card t u).2.isSome then none
            else some (decodeCell A G.leaders.card t u).1) := by
      rw [filterMap_sum, hold]
      unfold received
      apply Finset.sum_congr rfl
      intro y _
      rw [filterMap_replicate]
      by_cases hs : (decodeCell A G.leaders.card t (history G t y)).2.isSome = true
      · simp [hs]
      · simp [hs]
    show (if (execution A G t x).2.isSome then execution A G t x else
      (A.update G.leaders.card (execution A G t x).1 (received G (t + 1) (execution A G t) x)
          (outdegree G (t + 1) x),
       A.output (A.update G.leaders.card (execution A G t x).1
          (received G (t + 1) (execution A G t) x) (outdegree G (t + 1) x)) G.leaders.card)) = _
    rw [hrec, ih x]
    rfl
theorem frozen {S : Type u} (A : Protocol S) {n : ℕ} (G : NetworkModel n) (t : ℕ) (x : Fin n)
    (k : ℕ) (hk : (execution A G t x).2 = some k) :
    ∀ d, execution A G (t + d) x = execution A G t x := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show (if (execution A G (t + d) x).2.isSome then execution A G (t + d) x else _) = _
    rw [ih, hk]
    simp
theorem output_correct {S : Type u} (A : Protocol S) (hA : SolvesCounting A) {n : ℕ}
    (G : NetworkModel n) (hG : Admissible G) (t : ℕ) (x : Fin n) (k : ℕ)
    (hk : (execution A G t x).2 = some k) : k = n := by
  obtain ⟨t0, _, h0⟩ := hA n G hG x
  rcases le_total t t0 with h | h
  · have := frozen A G t x k hk (t0 - t)
    rw [Nat.add_sub_cancel' h] at this
    rw [this, hk] at h0
    exact Option.some.inj h0
  · have := frozen A G t0 x n h0 (t - t0)
    rw [Nat.add_sub_cancel' h] at this
    rw [this, h0] at hk
    exact (Option.some.inj hk).symm
theorem generic {S : Type u} (A : Protocol S) (hA : SolvesCounting A) {n n' : ℕ}
    (G : NetworkModel n) (G' : NetworkModel n') (hG : Admissible G) (hG' : Admissible G')
    (hcard : G.leaders.card = G'.leaders.card) (hne : n ≠ n') (x : Fin n) (x' : Fin n')
    (T : ℕ) (hagree : ∀ t, t < T → history G t x = history G' t x') :
    ∀ t, AllHalted A G t → T ≤ t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hs := ht x
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  have hk' : (execution A G' t x').2 = some k := by
    rw [execution_eq_decode A G', ← hcard, ← hagree t hlt, ← execution_eq_decode A G]
    exact hk
  have e1 := output_correct A hA G hG t x k hk
  have e2 := output_correct A hA G' hG' t x' k hk'
  exact hne (e1.symm.trans e2)
theorem lower : ∀ (S : Type u) (A : Protocol S), SolvesCounting A →
    ∀ n ell : ℕ, 1 ≤ ell → ell ≤ n →
      ∃ G : NetworkModel n, Admissible G ∧ G.leaders.card = ell ∧
        ∀ t : ℕ, AllHalted A G t → sharpTime n ell ≤ t := by
  intro S A hA n ell h1 h2
  by_cases hnl : n = ell
  · subst hnl
    obtain ⟨G, G', x, x', hG, hG', hc, hc', hag⟩ := all_leaders_path_vistas n h1
    refine ⟨G, hG, hc, generic A hA G G' hG hG' (hc.trans hc'.symm) (by omega) x x' _ ?_⟩
    intro t ht
    simp only [sharpTime, if_true] at ht
    exact hag t (by omega)
  · by_cases hl1 : ell = 1
    · subst hl1
      obtain ⟨G, G', x, x', hG, hG', hc, hc', hag⟩ := single_leader_path_vistas n (by omega)
      refine ⟨G, hG, hc, generic A hA G G' hG hG' (hc.trans hc'.symm) (by omega) x x' _ ?_⟩
      intro t ht
      simp only [sharpTime, hnl, if_false, if_true] at ht
      exact hag t (by omega)
    · obtain ⟨G, G', x, x', hG, hG', hc, hc', _, _, _, _, hag⟩ :=
        matching_leader_vistas n ell (by omega) (by omega)
      refine ⟨G, hG, hc, generic A hA G G' hG hG' (hc.trans hc'.symm) (by omega) x x' _ ?_⟩
      intro t ht
      simp only [sharpTime, hnl, hl1, if_false] at ht
      exact hag t (by omega)
end GlueLower
end AnonymousDirectedCounting.Exact

open AnonymousDirectedCounting.Exact

theorem solution :
    ∀ (S : Type u) (A : Protocol S), SolvesCounting A →
      ∀ n ell : ℕ, 1 ≤ ell → ell ≤ n →
        ∃ G : NetworkModel n, Admissible G ∧ G.leaders.card = ell ∧
          ∀ t : ℕ, AllHalted A G t → sharpTime n ell ≤ t :=
  GlueLower.lower
