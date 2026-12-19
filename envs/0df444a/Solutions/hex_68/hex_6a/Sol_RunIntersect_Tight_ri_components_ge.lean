-- Prove2me | solution 1 for RunIntersect.Tight.ri_components_ge
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:17:30.774273+00:00
-- url     : https://prove2.me/submissions/29bf1790-fb1e-4e41-8ce9-ad45eeaba444

import Mathlib
import Definitions.hex_6f.hex_83.Def_RunIntersect_Tight_Setting

set_option autoImplicit false
open RunIntersect.Tight

private lemma prefixUnion_append_of_le {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (A : Finset α) (k : ℕ) (hk : k ≤ l.length) :
    prefixUnion (l ++ [A]) k = prefixUnion l k := by
  unfold prefixUnion
  rw [List.take_append_of_le_length hk]

private lemma prefixUnion_append_last {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (A : Finset α) :
    prefixUnion (l ++ [A]) (l.length + 1) = prefixUnion l l.length ∪ A := by
  unfold prefixUnion
  have htake : (l ++ [A]).take (l.length + 1) = l ++ [A] := by
    rw [List.take_of_length_le (by simp)]
  rw [htake, List.take_length, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
  clear htake
  induction l with
  | nil => simp
  | cons B t ih =>
    simp only [List.foldr_cons]
    rw [ih, Finset.union_assoc]

private lemma mem_prefixUnion_iff {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (k : ℕ) (x : α) :
    x ∈ prefixUnion l k ↔ ∃ A ∈ l.take k, x ∈ A := by
  unfold prefixUnion
  induction (l.take k) with
  | nil => simp
  | cons B t ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨A, hA, hx⟩)
      · exact ⟨B, Or.inl rfl, h⟩
      · exact ⟨A, Or.inr hA, hx⟩
    · rintro ⟨A, rfl | hA, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨A, hA, hx⟩

private lemma getD_append_left {α : Type*} (l : List (Finset α)) (A : Finset α) (k : ℕ) (hk : k < l.length) :
    (l ++ [A]).getD k ∅ = l.getD k ∅ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getD_append_last {α : Type*} (l : List (Finset α)) (A : Finset α) :
    (l ++ [A]).getD l.length ∅ = A := by
  simp [List.getD_eq_getElem?_getD]

private lemma Nset_append_left {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (A : Finset α) (k : ℕ) (hk : k < l.length) :
    Nset (l ++ [A]) k = Nset l k := by
  unfold Nset
  rw [getD_append_left l A k hk, prefixUnion_append_of_le l A k (le_of_lt hk)]

private lemma Nset_append_last {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (A : Finset α) :
    Nset (l ++ [A]) l.length = A ∩ prefixUnion l l.length := by
  unfold Nset
  rw [getD_append_last, prefixUnion_append_of_le l A l.length le_rfl]

private lemma exists_coloring {α : Type*} [DecidableEq α] (W : Finset α)
    (l : List (Finset α)) (hsub : ∀ A ∈ l, A ⊆ W) (hne : ∀ A ∈ l, A.Nonempty) (hri : IsRIOrder l) :
    ∃ c : α → ℕ ⊕ α,
      (∀ A ∈ l, ∀ u ∈ A, ∀ v ∈ A, c u = c v) ∧
      (∀ w ∈ W, w ∉ prefixUnion l l.length → c w = Sum.inr w) ∧
      (∀ k < l.length, Nset l k = ∅ → ∃ w ∈ prefixUnion l l.length, c w = Sum.inl k) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨Sum.inr, ?_, ?_, ?_⟩
    · intro A hA; simp at hA
    · intro w _ _; rfl
    · intro k hk; simp at hk
  | append_singleton l A ih =>
    have hsub' : ∀ B ∈ l, B ⊆ W := fun B hB => hsub B (List.mem_append_left _ hB)
    have hne' : ∀ B ∈ l, B.Nonempty := fun B hB => hne B (List.mem_append_left _ hB)
    have hri' : IsRIOrder l := by
      intro k hk0 hklen
      obtain ⟨j, hjk, hsubN⟩ := hri k hk0 (by simp; omega)
      refine ⟨j, hjk, ?_⟩
      rw [Nset_append_left l A k hklen, getD_append_left l A j (lt_trans hjk hklen)] at hsubN
      exact hsubN
    obtain ⟨c', hc'_const, hc'_iso, hc'_hit⟩ := ih hsub' hne' hri'
    have hA_ne : A.Nonempty := hne A (by simp)
    by_cases hN : Nset (l ++ [A]) l.length = ∅
    · -- Case 1: A is disjoint from prefixUnion l l.length
      have hdisj : ∀ w ∈ A, w ∉ prefixUnion l l.length := by
        intro w hwA hwP
        have : w ∈ Nset (l ++ [A]) l.length := by
          rw [Nset_append_last]
          exact Finset.mem_inter.mpr ⟨hwA, hwP⟩
        rw [hN] at this
        exact Finset.notMem_empty w this
      let c : α → ℕ ⊕ α := fun w => if w ∈ A then Sum.inl l.length else c' w
      refine ⟨c, ?_, ?_, ?_⟩
      · intro B hB u hu v hv
        rcases List.mem_append.mp hB with hBl | hBA
        · have huP : u ∈ prefixUnion l l.length :=
            (mem_prefixUnion_iff l l.length u).mpr ⟨B, by rw [List.take_length]; exact hBl, hu⟩
          have hvP : v ∈ prefixUnion l l.length :=
            (mem_prefixUnion_iff l l.length v).mpr ⟨B, by rw [List.take_length]; exact hBl, hv⟩
          have huA : u ∉ A := fun h => hdisj u h huP
          have hvA : v ∉ A := fun h => hdisj v h hvP
          dsimp [c]
          rw [if_neg huA, if_neg hvA]
          exact hc'_const B hBl u hu v hv
        · rw [List.mem_singleton] at hBA; subst hBA
          dsimp [c]
          rw [if_pos hu, if_pos hv]
      · intro w hwW hwNot
        have hEq : (l ++ [A]).length = l.length + 1 := by simp
        rw [hEq, prefixUnion_append_last, Finset.mem_union] at hwNot
        push Not at hwNot
        dsimp [c]
        rw [if_neg hwNot.2]
        exact hc'_iso w hwW hwNot.1
      · intro k hklen hkN
        have hEq : (l ++ [A]).length = l.length + 1 := by simp
        rw [hEq] at hklen ⊢
        rw [prefixUnion_append_last]
        by_cases hkl : k < l.length
        · rw [Nset_append_left l A k hkl] at hkN
          obtain ⟨w, hwP, hcw⟩ := hc'_hit k hkl hkN
          have hwA : w ∉ A := fun h => hdisj w h hwP
          refine ⟨w, Finset.mem_union_left _ hwP, ?_⟩
          dsimp [c]; rw [if_neg hwA]; exact hcw
        · have hkeq : k = l.length := by omega
          subst hkeq
          obtain ⟨w, hwA⟩ := hA_ne
          refine ⟨w, Finset.mem_union_right _ hwA, ?_⟩
          dsimp [c]; rw [if_pos hwA]
    · -- Case 2: Nset (l ++ [A]) l.length ≠ ∅
      have hlpos : 0 < l.length := by
        by_contra h0
        have hle : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hle
        apply hN
        simp [Nset, prefixUnion]
      obtain ⟨j, hjl, hNsub⟩ := hri l.length hlpos (by simp)
      rw [Nset_append_last, getD_append_left l A j hjl] at hNsub
      have hj_mem : l.getD j ∅ ∈ l := by
        rw [List.getD_eq_getElem _ _ hjl]
        exact List.getElem_mem hjl
      obtain ⟨x0, hx0⟩ := hne' (l.getD j ∅) hj_mem
      let val := c' x0
      let c : α → ℕ ⊕ α := fun w => if w ∈ A then val else c' w
      have hc_agree : ∀ w ∈ prefixUnion l l.length, c w = c' w := by
        intro w hwP
        dsimp [c]
        split_ifs with hwA
        · have hwJ : w ∈ l.getD j ∅ := hNsub (Finset.mem_inter.mpr ⟨hwA, hwP⟩)
          exact hc'_const (l.getD j ∅) hj_mem x0 hx0 w hwJ
        · rfl
      refine ⟨c, ?_, ?_, ?_⟩
      · intro B hB u hu v hv
        rcases List.mem_append.mp hB with hBl | hBA
        · have huP : u ∈ prefixUnion l l.length :=
            (mem_prefixUnion_iff l l.length u).mpr ⟨B, by rw [List.take_length]; exact hBl, hu⟩
          have hvP : v ∈ prefixUnion l l.length :=
            (mem_prefixUnion_iff l l.length v).mpr ⟨B, by rw [List.take_length]; exact hBl, hv⟩
          rw [hc_agree u huP, hc_agree v hvP]
          exact hc'_const B hBl u hu v hv
        · rw [List.mem_singleton] at hBA; subst hBA
          dsimp [c]; rw [if_pos hu, if_pos hv]
      · intro w hwW hwNot
        have hEq : (l ++ [A]).length = l.length + 1 := by simp
        rw [hEq, prefixUnion_append_last, Finset.mem_union] at hwNot
        push Not at hwNot
        dsimp [c]; rw [if_neg hwNot.2]
        exact hc'_iso w hwW hwNot.1
      · intro k hklen hkN
        have hEq : (l ++ [A]).length = l.length + 1 := by simp
        rw [hEq] at hklen ⊢
        rw [prefixUnion_append_last]
        have hkl : k < l.length := by
          by_contra hge
          have hkeq : k = l.length := by omega
          subst hkeq
          exact hN hkN
        rw [Nset_append_left l A k hkl] at hkN
        obtain ⟨w, hwP, hcw⟩ := hc'_hit k hkl hkN
        refine ⟨w, Finset.mem_union_left _ hwP, ?_⟩
        rw [hc_agree w hwP]; exact hcw

theorem _root_.solution {α : Type*} [DecidableEq α] (W : Finset α)
    (l : List (Finset α)) (hsub : ∀ A ∈ l, A ⊆ W) (hne : ∀ A ∈ l, A.Nonempty) (hri : IsRIOrder l) :
    ((Finset.range l.length).filter (fun k => Nset l k = ∅)).card + (W \ prefixUnion l l.length).card
      ≤ numComponents W (l : Multiset (Finset α)) := by
  obtain ⟨c, hc_const, hc_iso, hc_hit⟩ := exists_coloring W l hsub hne hri
  let G := twoSection W (l : Multiset (Finset α))
  have hc_adj : ∀ u v : W, G.Adj u v → c u.val = c v.val := by
    intro u v ⟨_, A, hAmem, huA, hvA⟩
    exact hc_const A (Multiset.mem_coe.mp hAmem) u.val huA v.val hvA
  let f : G.ConnectedComponent → ℕ ⊕ α :=
    SimpleGraph.ConnectedComponent.lift (fun v : W => c v.val) (by
      intro u v p hp
      clear hp
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hc_adj _ _ hadj).trans ih)
  have hprefix_sub : prefixUnion l l.length ⊆ W := by
    intro w hw
    obtain ⟨A, hA, hwA⟩ := (mem_prefixUnion_iff l l.length w).mp hw
    rw [List.take_length] at hA
    exact hsub A hA hwA
  let S1 : Finset (ℕ ⊕ α) := ((Finset.range l.length).filter (fun k => Nset l k = ∅)).image Sum.inl
  let S2 : Finset (ℕ ⊕ α) := (W \ prefixUnion l l.length).image Sum.inr
  let S : Finset (ℕ ⊕ α) := S1 ∪ S2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨w, _, h⟩ := Finset.mem_image.mp hx2
    cases h
  have hScard : S.card = ((Finset.range l.length).filter (fun k => Nset l k = ∅)).card +
      (W \ prefixUnion l l.length).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
  have hS_sub : S ⊆ Finset.univ.image f := by
    intro x hx
    rw [Finset.mem_image]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx1
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨w, hwP, hcw⟩ := hc_hit k hk.1 hk.2
      exact ⟨G.connectedComponentMk ⟨w, hprefix_sub hwP⟩, Finset.mem_univ _, hcw⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx2
      rw [Finset.mem_sdiff] at hw
      exact ⟨G.connectedComponentMk ⟨w, hw.1⟩, Finset.mem_univ _, hc_iso w hw.1 hw.2⟩
  have hle : S.card ≤ (Finset.univ.image f).card := Finset.card_le_card hS_sub
  have himg : (Finset.univ.image f).card ≤ Fintype.card G.ConnectedComponent := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset G.ConnectedComponent).card := Finset.card_image_le
      _ = Fintype.card G.ConnectedComponent := rfl
  rw [← hScard]
  unfold numComponents
  rw [Nat.card_eq_fintype_card]
  exact le_trans hle himg
