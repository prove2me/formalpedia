-- Prove2me | solution 1 for CatalyticNC2.pivotOp_unfold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:40:15.886303+00:00
-- url     : https://prove2.me/submissions/aeb4caac-d979-47a9-aa9c-467627062606

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
open CatalyticNC2

namespace CatalyticNC2.Sol_pivotOp_unfold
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

theorem sumOver_mul_const (J : Finset (Fin (w + 1))) (s : CutStates w W) (F : Table w W)
    (a : ZMod 2) : sumOver J s F * a = sumOver J s (fun t => F t * a) := by
  unfold sumOver
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem const_mul_sumOver (J : Finset (Fin (w + 1))) (s : CutStates w W) (F : Table w W)
    (a : ZMod 2) : a * sumOver J s F = sumOver J s (fun t => a * F t) := by
  unfold sumOver
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem sumOver_sumOver {J1 J2 : Finset (Fin (w + 1))} (hd : Disjoint J1 J2)
    (s : CutStates w W) (F : Table w W) :
    sumOver J2 s (fun t => sumOver J1 t F) = sumOver (J1 ∪ J2) s F := by
  unfold sumOver
  have h1 : ∀ t : CutStates w W,
      (if ∀ c, c ∉ J2 → t c = s c then
          ∑ u : CutStates w W, if ∀ c, c ∉ J1 → u c = t c then F u else 0 else 0) =
        ∑ u : CutStates w W,
          if (∀ c, c ∉ J2 → t c = s c) ∧ (∀ c, c ∉ J1 → u c = t c) then F u else 0 := by
    intro t
    by_cases h : ∀ c, c ∉ J2 → t c = s c
    · rw [if_pos h]
      exact Finset.sum_congr rfl fun u _ =>
        if_congr (Iff.intro (fun h' => ⟨h, h'⟩) (fun h' => h'.2)) rfl rfl
    · rw [if_neg h]
      exact (Finset.sum_eq_zero fun u _ => if_neg fun h' => h h'.1).symm
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : ∀ c, c ∉ J1 ∪ J2 → u c = s c
  · rw [if_pos hu, Finset.sum_eq_single (fun c => if c ∈ J2 then u c else s c)]
    · rw [if_pos]
      refine ⟨fun c hc => by simp only [hc, if_false], fun c hc => ?_⟩
      by_cases h2 : c ∈ J2
      · simp only [h2, if_true]
      · simp only [h2, if_false]
        exact hu c (by simp only [Finset.mem_union, hc, h2, or_self, not_false_eq_true])
    · intro t _ ht
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply ht
      funext c
      by_cases hc : c ∈ J2
      · simp only [hc, if_true]
        exact (h2 c (Finset.disjoint_right.mp hd hc)).symm
      · simp only [hc, if_false]
        exact h1 c hc
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hu]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hu
    intro c hc
    rw [Finset.mem_union, not_or] at hc
    rw [h2 c hc.1, h1 c hc.2]

theorem leftCuts_union (A B : Finset (Fin w)) :
    leftCuts (A ∪ B) = leftCuts A ∪ leftCuts B := Finset.image_union _ _

theorem rightCuts_union (A B : Finset (Fin w)) :
    rightCuts (A ∪ B) = rightCuts A ∪ rightCuts B := Finset.image_union _ _

theorem left_disj {A B : Finset (Fin w)} (h : Disjoint A B) (c : Fin (w + 1)) :
    c ∈ leftCuts A → c ∈ leftCuts B → False := by
  simp only [leftCuts, Finset.mem_image]
  rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  rw [Fin.castSucc_inj] at hab
  subst hab
  exact Finset.disjoint_left.mp h ha hb

theorem right_disj {A B : Finset (Fin w)} (h : Disjoint A B) (c : Fin (w + 1)) :
    c ∈ rightCuts A → c ∈ rightCuts B → False := by
  simp only [rightCuts, Finset.mem_image]
  rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  rw [Fin.succ_inj] at hab
  subst hab
  exact Finset.disjoint_left.mp h ha hb

theorem junction_disj {A B C : Finset (Fin w)} (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Disjoint (junctionCuts A B) (junctionCuts (A ∪ B) C) := by
  rw [Finset.disjoint_left]
  intro c
  have h2 := left_disj hAC c
  have h3 := left_disj hBC c
  have h5 := right_disj hAC c
  have h6 := right_disj hBC c
  simp only [junctionCuts, leftCuts_union, rightCuts_union, Finset.mem_union,
    Finset.mem_inter]
  by_cases _hLA : c ∈ leftCuts A <;> by_cases _hLB : c ∈ leftCuts B <;>
    by_cases _hLC : c ∈ leftCuts C <;> by_cases _hRA : c ∈ rightCuts A <;>
    by_cases _hRB : c ∈ rightCuts B <;> by_cases _hRC : c ∈ rightCuts C <;> simp_all

theorem junction_disj' {A B C : Finset (Fin w)} (hAB : Disjoint A B) (hAC : Disjoint A C) :
    Disjoint (junctionCuts B C) (junctionCuts A (B ∪ C)) := by
  rw [Finset.disjoint_left]
  intro c
  have h1 := left_disj hAB c
  have h2 := left_disj hAC c
  have h4 := right_disj hAB c
  have h5 := right_disj hAC c
  simp only [junctionCuts, leftCuts_union, rightCuts_union, Finset.mem_union,
    Finset.mem_inter]
  by_cases _hLA : c ∈ leftCuts A <;> by_cases _hLB : c ∈ leftCuts B <;>
    by_cases _hLC : c ∈ leftCuts C <;> by_cases _hRA : c ∈ rightCuts A <;>
    by_cases _hRB : c ∈ rightCuts B <;> by_cases _hRC : c ∈ rightCuts C <;> simp_all

theorem boundary_not_junction {A B C : Finset (Fin w)} (hAC : Disjoint A C)
    (hBC : Disjoint B C) (c : Fin (w + 1)) (hc : c ∈ boundaryCuts C) :
    c ∉ junctionCuts A B := by
  have h2 := left_disj hAC c
  have h3 := left_disj hBC c
  have h5 := right_disj hAC c
  have h6 := right_disj hBC c
  simp only [junctionCuts, boundaryCuts, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff] at hc ⊢
  by_cases _hLA : c ∈ leftCuts A <;> by_cases _hLB : c ∈ leftCuts B <;>
    by_cases _hLC : c ∈ leftCuts C <;> by_cases _hRA : c ∈ rightCuts A <;>
    by_cases _hRB : c ∈ rightCuts B <;> by_cases _hRC : c ∈ rightCuts C <;> simp_all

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

end CatalyticNC2.Sol_pivotOp_unfold

open CatalyticNC2.Sol_pivotOp_unfold in
theorem solution {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (X : Finset (Fin w)) (k : ℕ)
    (σ : ℕ → Fin w) (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) (s : CutStates w W) :
    pivotOp M σ k Y s =
      ∑ q ∈ Finset.range (2 * k + 1),
        sumOver
          (junctionCuts (childArc σ (2 * k + 1) k q) {σ q} ∪
            junctionCuts (childArc σ (2 * k + 1) k q ∪ {σ q})
              (childArc σ (2 * k + 1) k (q + k)))
          s
          (fun t =>
            Y (childArc σ (2 * k + 1) k q) t * M (σ q) (t (σ q).castSucc) (t (σ q).succ) *
              Y (childArc σ (2 * k + 1) k (q + k)) t) := by
  unfold pivotOp
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨_, d2, _⟩ := arc_facts σ k X hσ q (Finset.mem_range.1 hq)
  rw [Finset.disjoint_union_left] at d2
  have hd1 := junction_disj (A := childArc σ (2 * k + 1) k q) (B := {σ q}) d2.1 d2.2
  have hRc := boundary_not_junction (A := childArc σ (2 * k + 1) k q) (B := {σ q}) d2.1 d2.2
  simp only [glue]
  refine Eq.trans ?_ (sumOver_sumOver hd1 s _)
  refine sumOver_congr fun t _ => ?_
  rw [sumOver_mul_const]
  refine sumOver_congr fun u hu => ?_
  rw [hY _ t u fun c hc => (hu c (hRc c hc)).symm]
  rfl
