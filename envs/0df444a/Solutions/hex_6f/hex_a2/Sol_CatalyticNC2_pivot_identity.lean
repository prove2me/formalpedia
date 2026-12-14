-- Prove2me | solution 1 for CatalyticNC2.pivot_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:05:56.579476+00:00
-- url     : https://prove2.me/submissions/969d11b9-711a-413c-83b4-739275d44259

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Theorems.hex_9e.hex_1b.Thm_CatalyticNC2_glue_comm_assoc
import Theorems.hex_37.hex_7e.Thm_CatalyticNC2_glue_bilinear
import Theorems.hex_bb.hex_f8.Thm_CatalyticNC2_glue_trueTable
open CatalyticNC2

namespace CatalyticNC2.Sol_pivot_identity
open Finset

variable {w W : ℕ}

theorem sumOver_congr {J : Finset (Fin (w + 1))} {s : CutStates w W} {F G : Table w W}
    (h : ∀ t : CutStates w W, (∀ c, c ∉ J → t c = s c) → F t = G t) :
    sumOver J s F = sumOver J s G := by
  unfold sumOver
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · exact h t ht
  · rfl

theorem sumOver_reparam (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W) :
    sumOver J s F = sumOver J s' (fun t => F (fun c => if c ∈ J then t c else s c)) := by
  unfold sumOver
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun t c => if c ∈ J then t c else s' c)
    (fun t c => if c ∈ J then t c else s c) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    congr 1
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact ht c hc

theorem sumOver_eq_of (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W)
    (h : ∀ t t' : CutStates w W, (∀ c ∈ J, t c = t' c) → (∀ c, c ∉ J → t c = s c) →
      (∀ c, c ∉ J → t' c = s' c) → F t = F t') :
    sumOver J s F = sumOver J s' F := by
  rw [sumOver_reparam J s s' F]
  refine sumOver_congr fun t ht => ?_
  refine h _ t (fun c hc => by simp only [hc, if_true]) (fun c hc => by simp only [hc, if_false])
    ht

theorem livesOn_trueTable (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X : Finset (Fin w)) :
    LivesOn (trueTable M X) X := by
  intro s s' h
  unfold trueTable
  refine sumOver_eq_of _ _ _ _ fun t t' hJ ht ht' => ?_
  have key : ∀ c, c ∈ leftCuts X ∪ rightCuts X → t c = t' c := by
    intro c hc
    by_cases hi : c ∈ interiorCuts X
    · exact hJ c hi
    · rw [ht c hi, ht' c hi]
      apply h
      simp only [boundaryCuts, interiorCuts, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hc hi ⊢
      tauto
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [key i.castSucc (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
    key i.succ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))]

theorem sumOver_empty (s : CutStates w W) (F : Table w W) : sumOver ∅ s F = F s := by
  unfold sumOver
  rw [Finset.sum_eq_single s]
  · rw [if_pos fun _ _ => rfl]
  · intro t _ ht
    rw [if_neg]
    intro h
    exact ht (funext fun c => h c (Finset.notMem_empty c))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem singleTable_eq (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (i : Fin w) :
    singleTable M i = trueTable M {i} := by
  funext s
  have h0 : interiorCuts ({i} : Finset (Fin w)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    simp only [interiorCuts, leftCuts, rightCuts, Finset.image_singleton, Finset.mem_inter,
      Finset.mem_singleton] at hc
    exact absurd (hc.1.symm.trans hc.2) (Fin.castSucc_lt_succ (i := i)).ne
  simp only [trueTable, h0, sumOver_empty, singleTable, Finset.prod_singleton]

theorem mod_cases {N a : ℕ} (ha : a < 2 * N) : a % N < N ∧ (a % N = a ∨ a % N + N = a) := by
  have hN : 0 < N := by omega
  refine ⟨Nat.mod_lt _ hN, ?_⟩
  by_cases h : a < N
  · left
    exact Nat.mod_eq_of_lt h
  · right
    obtain ⟨b, rfl⟩ : ∃ b, a = b + N := ⟨a - N, by omega⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mod_eq' {N a m : ℕ} (hm : m < N) (h : a = m ∨ a = m + N) : a % N = m := by
  rcases h with rfl | rfl
  · exact Nat.mod_eq_of_lt hm
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]

theorem mem_childArc (σ : ℕ → Fin w) (N k j : ℕ) (x : Fin w) :
    x ∈ childArc σ N k j ↔ ∃ i, i < k ∧ σ ((j + 1 + i) % N) = x := by
  simp only [childArc, Finset.mem_image, Finset.mem_range]

theorem childArc_mod (σ : ℕ → Fin w) (N k j : ℕ) :
    childArc σ N k (j % N) = childArc σ N k j := by
  have h : ∀ i, (j % N + 1 + i) % N = (j + 1 + i) % N := by
    intro i
    rw [add_assoc, add_assoc, Nat.mod_add_mod]
  simp only [childArc, h]

theorem arc_facts (σ : ℕ → Fin w) (k : ℕ) (X : Finset (Fin w))
    (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X) (q : ℕ) (hq : q < 2 * k + 1) :
    Disjoint (childArc σ (2 * k + 1) k q) {σ q} ∧
      Disjoint (childArc σ (2 * k + 1) k q ∪ {σ q}) (childArc σ (2 * k + 1) k (q + k)) ∧
      childArc σ (2 * k + 1) k q ∪ {σ q} ∪ childArc σ (2 * k + 1) k (q + k) = X := by
  have hinj : ∀ a b, a < 2 * k + 1 → b < 2 * k + 1 → σ a = σ b → a = b := fun a b ha hb h =>
    hσ.injOn (Finset.mem_coe.2 (Finset.mem_range.2 ha)) (Finset.mem_coe.2 (Finset.mem_range.2 hb)) h
  have hmaps : ∀ a, a < 2 * k + 1 → σ a ∈ X := fun a ha =>
    Finset.mem_coe.1 (hσ.mapsTo (Finset.mem_coe.2 (Finset.mem_range.2 ha)))
  have hsurj : ∀ x ∈ X, ∃ m, m < 2 * k + 1 ∧ σ m = x := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := hσ.surjOn (Finset.mem_coe.2 hx)
    exact ⟨m, Finset.mem_range.1 (Finset.mem_coe.1 hm), rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right, mem_childArc]
    rintro ⟨i, hi, h⟩
    obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + 1 + i) (by omega)
    have := hinj _ _ h1 hq h
    omega
  · rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_childArc] at hx hx'
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨i', hi', h⟩ := hx'
      obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + 1 + i) (by omega)
      obtain ⟨h1', h2'⟩ := mod_cases (N := 2 * k + 1) (a := q + k + 1 + i') (by omega)
      have := hinj _ _ h1' h1 h
      omega
    · rw [Finset.disjoint_singleton_left, mem_childArc]
      rintro ⟨i, hi, h⟩
      obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + k + 1 + i) (by omega)
      have := hinj _ _ h1 hq h
      omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_singleton, mem_childArc]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩)
      · exact hmaps _ (Nat.mod_lt _ (by omega))
      · exact hmaps _ hq
      · exact hmaps _ (Nat.mod_lt _ (by omega))
    · intro hx
      obtain ⟨m, hm, rfl⟩ := hsurj x hx
      by_cases h0 : m = q
      · exact Or.inl (Or.inr (by rw [h0]))
      by_cases h1 : q < m
      · by_cases h2 : m ≤ q + k
        · exact Or.inl (Or.inl ⟨m - q - 1, by omega,
            by rw [mod_eq' hm (Or.inl (by omega))]⟩)
        · exact Or.inr ⟨m - q - k - 1, by omega,
            by rw [mod_eq' hm (Or.inl (by omega))]⟩
      · by_cases h2 : m + (2 * k + 1) ≤ q + k
        · exact Or.inl (Or.inl ⟨m + (2 * k + 1) - q - 1, by omega,
            by rw [mod_eq' hm (Or.inr (by omega))]⟩)
        · exact Or.inr ⟨m + (2 * k + 1) - q - k - 1, by omega,
            by rw [mod_eq' hm (Or.inr (by omega))]⟩

theorem term_expand (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X B B' : Finset (Fin w))
    (x : Fin w) (d1 : Disjoint B {x}) (d2 : Disjoint (B ∪ {x}) B') (hU : B ∪ {x} ∪ B' = X)
    (YB YB' : Table w W) (hYB : LivesOn YB B) (hYB' : LivesOn YB' B') :
    glue (B ∪ {x}) B' (glue B {x} (YB + trueTable M B) (singleTable M x))
        (YB' + trueTable M B') =
      glue (B ∪ {x}) B' (glue B {x} YB (singleTable M x)) YB' +
        glue B (X \ B) YB (trueTable M (X \ B)) +
        glue B' (X \ B') YB' (trueTable M (X \ B')) + trueTable M X := by
  have dAC : Disjoint B B' := (Finset.disjoint_union_left.1 d2).1
  have dBC : Disjoint {x} B' := (Finset.disjoint_union_left.1 d2).2
  have hX1 : X \ B = {x} ∪ B' := by
    rw [← hU, Finset.union_assoc]
    exact Finset.union_sdiff_cancel_left (Finset.disjoint_union_right.2 ⟨d1, dAC⟩)
  have hX2 : X \ B' = B ∪ {x} := by
    rw [← hU]
    exact Finset.union_sdiff_cancel_right d2
  have assoc := (glue_comm_assoc B {x} B' d1 dAC dBC YB (trueTable M {x}) (trueTable M B') hYB
    (livesOn_trueTable M _) (livesOn_trueTable M _)).2
  have comm := (glue_comm_assoc (B ∪ {x}) B' ∅ d2 (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _) (trueTable M (B ∪ {x})) YB' (fun _ => 0)
    (livesOn_trueTable M _) hYB' (fun _ _ _ => rfl)).1
  rw [glue_trueTable M {x} B' dBC] at assoc
  rw [hX1, hX2, singleTable_eq,
    (glue_bilinear B {x} YB (trueTable M B) (trueTable M {x}) (trueTable M {x})).1,
    (glue_bilinear (B ∪ {x}) B' (glue B {x} YB (trueTable M {x}))
      (glue B {x} (trueTable M B) (trueTable M {x})) (YB' + trueTable M B')
      (YB' + trueTable M B')).1,
    (glue_bilinear (B ∪ {x}) B' (glue B {x} YB (trueTable M {x}))
      (glue B {x} YB (trueTable M {x})) YB' (trueTable M B')).2,
    (glue_bilinear (B ∪ {x}) B' (glue B {x} (trueTable M B) (trueTable M {x}))
      (glue B {x} (trueTable M B) (trueTable M {x})) YB' (trueTable M B')).2,
    glue_trueTable M B {x} d1, glue_trueTable M (B ∪ {x}) B' d2, hU, assoc, comm]
  abel

end CatalyticNC2.Sol_pivot_identity

open CatalyticNC2.Sol_pivot_identity in
theorem solution {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (X : Finset (Fin w)) (k : ℕ) (hk : 1 ≤ k) (hcard : X.card = 2 * k + 1)
    (σ : ℕ → Fin w) (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) :
    trueTable M X =
      pivotOp M σ k Y + pivotOp M σ k (fun B => Y B + trueTable M B) := by
  funext s
  have h2 : pivotOp M σ k (fun B => Y B + trueTable M B) s =
      ∑ q ∈ Finset.range (2 * k + 1),
        (glue (childArc σ (2 * k + 1) k q ∪ {σ q}) (childArc σ (2 * k + 1) k (q + k))
            (glue (childArc σ (2 * k + 1) k q) {σ q} (Y (childArc σ (2 * k + 1) k q))
              (singleTable M (σ q)))
            (Y (childArc σ (2 * k + 1) k (q + k))) +
          glue (childArc σ (2 * k + 1) k q) (X \ childArc σ (2 * k + 1) k q)
            (Y (childArc σ (2 * k + 1) k q)) (trueTable M (X \ childArc σ (2 * k + 1) k q)) +
          glue (childArc σ (2 * k + 1) k (q + k)) (X \ childArc σ (2 * k + 1) k (q + k))
            (Y (childArc σ (2 * k + 1) k (q + k)))
            (trueTable M (X \ childArc σ (2 * k + 1) k (q + k))) +
          trueTable M X) s := by
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨d1, d2, hU⟩ := arc_facts σ k X hσ q (Finset.mem_range.1 hq)
    exact congrFun (term_expand M X _ _ _ d1 d2 hU _ _ (hY _) (hY _)) s
  have hshift : ∑ q ∈ Finset.range (2 * k + 1),
      glue (childArc σ (2 * k + 1) k (q + k)) (X \ childArc σ (2 * k + 1) k (q + k))
        (Y (childArc σ (2 * k + 1) k (q + k)))
        (trueTable M (X \ childArc σ (2 * k + 1) k (q + k))) s =
      ∑ q ∈ Finset.range (2 * k + 1),
        glue (childArc σ (2 * k + 1) k q) (X \ childArc σ (2 * k + 1) k q)
          (Y (childArc σ (2 * k + 1) k q)) (trueTable M (X \ childArc σ (2 * k + 1) k q)) s := by
    refine Finset.sum_nbij' (fun q => (q + k) % (2 * k + 1)) (fun q => (q + (k + 1)) % (2 * k + 1))
      ?_ ?_ ?_ ?_ ?_
    · intro q _
      exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    · intro q _
      exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    · intro q hq
      show ((q + k) % (2 * k + 1) + (k + 1)) % (2 * k + 1) = q
      rw [Nat.mod_add_mod, show q + k + (k + 1) = q + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Finset.mem_range.1 hq)]
    · intro q hq
      show ((q + (k + 1)) % (2 * k + 1) + k) % (2 * k + 1) = q
      rw [Nat.mod_add_mod, show q + (k + 1) + k = q + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Finset.mem_range.1 hq)]
    · intro q _
      show _ = glue (childArc σ (2 * k + 1) k ((q + k) % (2 * k + 1))) _ _ _ s
      rw [childArc_mod]
  have hpiv : pivotOp M σ k Y s = ∑ q ∈ Finset.range (2 * k + 1),
      glue (childArc σ (2 * k + 1) k q ∪ {σ q}) (childArc σ (2 * k + 1) k (q + k))
        (glue (childArc σ (2 * k + 1) k q) {σ q} (Y (childArc σ (2 * k + 1) k q))
          (singleTable M (σ q)))
        (Y (childArc σ (2 * k + 1) k (q + k))) s := rfl
  have h2' : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [Pi.add_apply, h2]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [hshift, ← hpiv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h2', one_mul]
  have hp := CharTwo.add_self_eq_zero (pivotOp M σ k Y s)
  have hS := CharTwo.add_self_eq_zero (∑ q ∈ Finset.range (2 * k + 1),
    glue (childArc σ (2 * k + 1) k q) (X \ childArc σ (2 * k + 1) k q)
      (Y (childArc σ (2 * k + 1) k q)) (trueTable M (X \ childArc σ (2 * k + 1) k q)) s)
  linear_combination (-1 : ZMod 2) * hp - hS
