-- Prove2me | solution 1 for PlanarDFVS.SingleExp.loop_preprocessing
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:31:20.242098+00:00
-- url     : https://prove2.me/submissions/116e89a3-ef0f-4586-989c-228754b2c9ed

import Mathlib
import Definitions.hex_fd.hex_78.Def_PlanarDFVS_SingleExp_Interfaces

open scoped BigOperators
open Classical

namespace PlanarDFVS.SingleExp

namespace LoopProof

variable {n m : ℕ}

/-- In a walk, each arc's head is the next arc's tail, and the last arc's head is the end. -/
theorem walk_head (G : Graph n m) :
    ∀ (es : List (Fin m)) (u w : Fin n), Walk G u w es →
      ∀ (i : ℕ) (hi : i < es.length),
        G.head es[i] = if h : i + 1 < es.length then G.tail es[i + 1] else w
  | [], _, _, _, i, hi => by simp at hi
  | e :: es, u, w, hw, i, hi => by
    obtain ⟨_, hw'⟩ := hw
    cases i with
    | zero =>
      cases es with
      | nil => simpa [Walk] using hw'
      | cons e' es' =>
        obtain ⟨h1, _⟩ := hw'
        simp [h1]
    | succ j =>
      have hj : j < es.length := by simp at hi; omega
      have := walk_head G es _ _ hw' j hj
      simp only [List.getElem_cons_succ, List.length_cons]
      rw [this]
      by_cases h : j + 1 < es.length
      · rw [dif_pos h, dif_pos (by omega)]
      · rw [dif_neg h, dif_neg (by omega)]

theorem walk_start (G : Graph n m) (es : List (Fin m)) (u w : Fin n) (hw : Walk G u w es)
    (hne : 0 < es.length) : G.tail es[0] = u := by
  cases es with
  | nil => simp at hne
  | cons e es => exact hw.1

/-- A walk built from a sequence of arcs `e i` with `head (e i) = tail (e (i+1))`. -/
theorem walk_range (G : Graph n m) (x : ℕ → Fin n) (e : ℕ → Fin m)
    (ht : ∀ i, G.tail (e i) = x i) (hh : ∀ i, G.head (e i) = x (i + 1)) :
    ∀ k i, Walk G (x i) (x (i + k)) ((List.range k).map (fun j => e (i + j)))
  | 0, i => by simp [Walk]
  | k + 1, i => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨by simpa using ht i, ?_⟩
    rw [add_zero, hh i]
    have := walk_range G x e ht hh k (i + 1)
    have e1 : i + 1 + k = i + (k + 1) := by omega
    rw [e1] at this
    convert this using 2
    funext j
    simp only [Function.comp_apply]
    congr 1
    omega

theorem part1 (G : Graph n m) (A : Finset (Fin n)) :
    InducedAcyclic G A ↔ SupportAcyclic (support G) A := by
  constructor
  · intro hacyc r hr v hvA hS
    have hS' : ∀ i : Fin r, ∃ e, G.tail e = v i ∧
        G.head e = v ⟨(i.val + 1) % r, Nat.mod_lt _ hr⟩ := by
      intro i
      have := hS i
      simp only [support, decide_eq_true_eq] at this
      exact this
    choose f hf using hS'
    let x : ℕ → Fin n := fun i => v ⟨i % r, Nat.mod_lt _ hr⟩
    let e : ℕ → Fin m := fun i => f ⟨i % r, Nat.mod_lt _ hr⟩
    have ht : ∀ i, G.tail (e i) = x i := fun i => (hf _).1
    have hh : ∀ i, G.head (e i) = x (i + 1) := by
      intro i
      rw [(hf _).2]
      simp only [x]
      congr 2
      simp [Nat.add_mod]
    have hw := walk_range G x e ht hh r 0
    have hx : x (0 + r) = x 0 := by simp [x]
    rw [hx] at hw
    refine hacyc (x 0) _ hw ?_ ?_
    · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
      omega
    · intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨j, _, rfl⟩ := ha
      rw [ht]
      exact hvA _
  · intro hsupp v es hw hne hA
    have hr : 0 < es.length := List.length_pos_iff.mpr hne
    apply hsupp es.length hr (fun i => G.tail es[i])
    · intro i
      exact hA _ (List.getElem_mem _)
    · intro i
      simp only [support, decide_eq_true_eq]
      refine ⟨es[i], rfl, ?_⟩
      show G.head es[i.val] = G.tail (es[(i.val + 1) % es.length]'(Nat.mod_lt _ hr))
      rw [walk_head G es v v hw i i.isLt]
      by_cases h : i.val + 1 < es.length
      · rw [dif_pos h]
        simp only [Nat.mod_eq_of_lt h]
      · rw [dif_neg h]
        have : (i.val + 1) % es.length = 0 := by
          have : i.val + 1 = es.length := by omega
          rw [this, Nat.mod_self]
        simp only [this]
        exact (walk_start G es v v hw hr).symm

theorem loops_sub (G : Graph n m) (X : Finset (Fin n)) (hX : IsDFVS G X) :
    loopVertices G ⊆ X := by
  intro v hv
  simp only [loopVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨e, he1, he2⟩ := hv
  by_contra hvX
  apply hX v [e] ⟨he1, by simp [Walk, he2]⟩ (by simp)
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  simp [he1, hvX]

theorem feasible_iff (G : Graph n m) (k : ℕ) :
    Feasible G k ↔
      (loopVertices G).card ≤ k ∧
        ∃ Y : Finset (Fin n), Y ⊆ Finset.univ \ loopVertices G ∧
          Y.card ≤ k - (loopVertices G).card ∧
          InducedAcyclic G ((Finset.univ \ loopVertices G) \ Y) := by
  set L := loopVertices G with hL
  constructor
  · rintro ⟨X, hX, hk⟩
    have hLX : L ⊆ X := loops_sub G X hX
    refine ⟨(Finset.card_le_card hLX).trans hk, X \ L, ?_, ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
      exact hv.2
    · rw [Finset.card_sdiff_of_subset hLX]
      omega
    · have : (Finset.univ \ L) \ (X \ L) = Finset.univ \ X := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩ h3
          exact h2 ⟨h3, h1⟩
        · intro h
          exact ⟨fun h' => h (hLX h'), fun h' => h h'.1⟩
      rw [this]
      exact hX
  · rintro ⟨hLk, Y, hY, hYk, hacyc⟩
    refine ⟨L ∪ Y, ?_, ?_⟩
    · unfold IsDFVS
      have : Finset.univ \ (L ∪ Y) = (Finset.univ \ L) \ Y := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
        tauto
      rw [this]
      exact hacyc
    · have hdisj : Disjoint L Y := by
        rw [Finset.disjoint_left]
        intro v hvL hvY
        have := hY hvY
        simp only [Finset.mem_sdiff] at this
        exact this.2 hvL
      rw [Finset.card_union_of_disjoint hdisj]
      omega

theorem loop_preprocessing :
    (∀ (n m : ℕ) (G : Graph n m) (A : Finset (Fin n)),
      InducedAcyclic G A ↔ SupportAcyclic (support G) A) ∧
    (∀ (n m : ℕ) (G : Graph n m),
      (∀ X : Finset (Fin n), IsDFVS G X → loopVertices G ⊆ X) ∧
      ∀ k : ℕ, Feasible G k ↔
        (loopVertices G).card ≤ k ∧
        ∃ Y : Finset (Fin n), Y ⊆ Finset.univ \ loopVertices G ∧
          Y.card ≤ k - (loopVertices G).card ∧
          InducedAcyclic G ((Finset.univ \ loopVertices G) \ Y)) :=
  ⟨fun _ _ G A => part1 G A, fun _ _ G => ⟨loops_sub G, feasible_iff G⟩⟩

end LoopProof

end PlanarDFVS.SingleExp

open PlanarDFVS.SingleExp in
theorem solution :
    (∀ (n m : ℕ) (G : Graph n m) (A : Finset (Fin n)),
      InducedAcyclic G A ↔ SupportAcyclic (support G) A) ∧
    (∀ (n m : ℕ) (G : Graph n m),
      (∀ X : Finset (Fin n), IsDFVS G X → loopVertices G ⊆ X) ∧
      ∀ k : ℕ, Feasible G k ↔
        (loopVertices G).card ≤ k ∧
        ∃ Y : Finset (Fin n), Y ⊆ Finset.univ \ loopVertices G ∧
          Y.card ≤ k - (loopVertices G).card ∧
          InducedAcyclic G ((Finset.univ \ loopVertices G) \ Y)) :=
  LoopProof.loop_preprocessing

#print axioms solution
