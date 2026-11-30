-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.analyze_spec_rank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:16:17.493912+00:00
-- url     : https://prove2.me/submissions/6cff395a-c813-4af8-a8de-a610900ce8de

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
import Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
open scoped ENNReal
namespace GirthFiltering.RandomFiltering
namespace AnalyzeRank

abbrev R (L : List ActiveEdge) := Relation.ReflTransGen (listAdj L)

theorem joins_symm {e : ActiveEdge} {a b : ℕ} (h : e.Joins a b) : e.Joins b a := by
  unfold ActiveEdge.Joins at *; tauto

theorem listAdj_symm {L : List ActiveEdge} {a b : ℕ} (h : listAdj L a b) : listAdj L b a := by
  obtain ⟨e, he, h⟩ := h; exact ⟨e, he, joins_symm h⟩

theorem R_symm {L : List ActiveEdge} {a b : ℕ} (h : R L a b) : R L b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (listAdj_symm hbc) ih

theorem listAdj_cons {e : ActiveEdge} {L : List ActiveEdge} {a b : ℕ} :
    listAdj (e :: L) a b ↔ e.Joins a b ∨ listAdj L a b := by
  simp [listAdj]

theorem R_mono_cons {e : ActiveEdge} {L : List ActiveEdge} {a b : ℕ} (h : R L a b) :
    R (e :: L) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (listAdj_cons.2 (Or.inr hbc))

theorem R_cons_iff {e : ActiveEdge} {L : List ActiveEdge} {x y : ℕ} :
    R (e :: L) x y ↔ R L x y ∨ (R L x e.u ∧ R L e.v y) ∨ (R L x e.v ∧ R L e.u y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rename_i b c
      rcases listAdj_cons.1 hbc with hj | hL
      · rcases hj with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · subst hu; subst hv
          rcases ih with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
        · subst hu; subst hv
          rcases ih with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.tail hL)
        · exact Or.inr (Or.inl ⟨h1, h2.tail hL⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.tail hL⟩)
  · intro h
    have huv : R (e :: L) e.u e.v :=
      Relation.ReflTransGen.single (listAdj_cons.2 (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact R_mono_cons h1
    · exact ((R_mono_cons h1).trans huv).trans (R_mono_cons h2)
    · exact ((R_mono_cons h1).trans (R_symm huv)).trans (R_mono_cons h2)

theorem mem_listVertices {L : List ActiveEdge} {x : ℕ} :
    x ∈ listVertices L ↔ ∃ e ∈ L, e.u = x ∨ e.v = x := by
  simp only [listVertices, List.mem_toFinset, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr h⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩

theorem listAdj_mem {L : List ActiveEdge} {a b : ℕ} (h : listAdj L a b) :
    a ∈ listVertices L ∧ b ∈ listVertices L := by
  obtain ⟨e, he, h⟩ := h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨mem_listVertices.2 ⟨e, he, Or.inl h1⟩, mem_listVertices.2 ⟨e, he, Or.inr h2⟩⟩
  · exact ⟨mem_listVertices.2 ⟨e, he, Or.inr h1⟩, mem_listVertices.2 ⟨e, he, Or.inl h2⟩⟩

theorem R_mem {L : List ActiveEdge} {a b : ℕ} (h : R L a b) :
    a = b ∨ (a ∈ listVertices L ∧ b ∈ listVertices L) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    have := listAdj_mem hbc
    rcases ih with h | h
    · subst h; exact Or.inr this
    · exact Or.inr ⟨h.1, this.2⟩

theorem listVertices_cons_sub {e : ActiveEdge} {L : List ActiveEdge} :
    listVertices L ⊆ listVertices (e :: L) := by
  intro x hx
  obtain ⟨f, hf, h⟩ := mem_listVertices.1 hx
  exact mem_listVertices.2 ⟨f, List.mem_cons_of_mem _ hf, h⟩

theorem eu_mem {e : ActiveEdge} {L : List ActiveEdge} : e.u ∈ listVertices (e :: L) :=
  mem_listVertices.2 ⟨e, List.mem_cons_self, Or.inl rfl⟩

theorem ev_mem {e : ActiveEdge} {L : List ActiveEdge} : e.v ∈ listVertices (e :: L) :=
  mem_listVertices.2 ⟨e, List.mem_cons_self, Or.inr rfl⟩

/-! Walks -/

theorem walk_append {L : List ActiveEdge} {a b c : ℕ} {ts ts' : List (Fin L.length × Bool)}
    (h : IsListWalk L a ts b) (h' : IsListWalk L b ts' c) : IsListWalk L a (ts ++ ts') c := by
  induction ts generalizing a with
  | nil => simp only [IsListWalk] at h; subst h; simpa using h'
  | cons t ts ih =>
    simp only [IsListWalk, List.cons_append] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem walk_of_adj {L : List ActiveEdge} {a b : ℕ} (h : listAdj L a b) :
    ∃ ts, IsListWalk L a ts b := by
  obtain ⟨e, he, hj⟩ := h
  obtain ⟨i, rfl⟩ := List.get_of_mem he
  simp only [List.get_eq_getElem] at hj
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨[(i, true)], ?_⟩
    simp [IsListWalk, ActiveEdge.src, ActiveEdge.dst, h1, h2]
  · refine ⟨[(i, false)], ?_⟩
    simp [IsListWalk, ActiveEdge.src, ActiveEdge.dst, h1, h2]

theorem walk_of_R {L : List ActiveEdge} {a b : ℕ} (h : R L a b) :
    ∃ ts, IsListWalk L a ts b := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hbc ih =>
    obtain ⟨ts, hts⟩ := ih
    obtain ⟨ts', hts'⟩ := walk_of_adj hbc
    exact ⟨ts ++ ts', walk_append hts hts'⟩

theorem walk_shift {e : ActiveEdge} {L : List ActiveEdge} {a b : ℕ}
    {ts : List (Fin L.length × Bool)} (h : IsListWalk L a ts b) :
    IsListWalk (e :: L) a (ts.map (fun t => ((Fin.succ t.1 : Fin (L.length + 1)), t.2))) b := by
  induction ts generalizing a with
  | nil => simpa [IsListWalk] using h
  | cons t ts ih =>
    simp only [IsListWalk, List.map_cons] at h ⊢
    refine ⟨?_, ?_⟩
    · simpa using h.1
    · simpa using ih h.2

theorem cyclic_cons_of_R {e : ActiveEdge} {L : List ActiveEdge} (h : R L e.u e.v) :
    ListCyclic (e :: L) := by
  obtain ⟨ts, hts⟩ := walk_of_R (R_symm h)
  have hw := walk_shift (e := e) hts
  let t0 : Fin (e :: L).length × Bool := (⟨0, by simp⟩, true)
  have hcl : IsListWalk (e :: L) e.u
      (t0 :: ts.map (fun t => ((Fin.succ t.1 : Fin (L.length + 1)), t.2))) e.u := by
    simp only [IsListWalk]
    refine ⟨by simp [t0, ActiveEdge.src], ?_⟩
    simpa [t0, ActiveEdge.dst] using hw
  have hcount : ((t0 :: ts.map (fun t => ((Fin.succ t.1 : Fin (L.length + 1)), t.2))).map
      Prod.fst).count t0.1 = 1 := by
    simp only [List.map_cons, List.map_map]
    rw [List.count_cons_self, List.count_eq_zero_of_not_mem]
    simp only [List.mem_map, Function.comp, not_exists, not_and]
    intro x _ hx
    simp [t0, Fin.ext_iff] at hx
  obtain ⟨C, -, -⟩ := listGraph_api.1 _ _ _ _ hcl hcount
  exact ⟨C⟩

theorem cyclic_cons_mono {e : ActiveEdge} {L : List ActiveEdge} (h : ListCyclic L) :
    ListCyclic (e :: L) := by
  obtain ⟨C⟩ := h
  obtain ⟨C', -⟩ := listGraph_api.2.2.1 L (e :: L) id (fun _ => ⟨rfl, rfl⟩)
    (by simpa using (List.sublist_cons_self e L).subperm) C
  exact ⟨C'⟩


theorem get_cons_ne_zero {e : ActiveEdge} {L : List ActiveEdge} (x : Fin (e :: L).length)
    (hx : x.val ≠ 0) :
    (e :: L).get x = L.get ⟨x.val - 1, by have := x.isLt; simp at this; omega⟩ := by
  obtain ⟨k, hk⟩ := x
  cases k with
  | zero => exact absurd rfl hx
  | succ k => simp

theorem cyclic_cons_cases {e : ActiveEdge} {L : List ActiveEdge} (h : ListCyclic (e :: L)) :
    ListCyclic L ∨ R L e.u e.v := by
  obtain ⟨C⟩ := h
  by_cases h0 : ∃ j, (C.edge j).val = 0
  · right
    obtain ⟨j0, hj0⟩ := h0
    have hn := C.positive
    have hj0lt := j0.isLt
    let w : ℕ → ℕ := fun k => C.vertex ⟨(j0.val + 1 + k) % C.length, Nat.mod_lt _ hn⟩
    have step : ∀ k, k + 1 < C.length → R L (w k) (w (k + 1)) := by
      intro k hk
      let i : Fin C.length := ⟨(j0.val + 1 + k) % C.length, Nat.mod_lt _ hn⟩
      have hne : i ≠ j0 := by
        intro hij
        have h1 : (j0.val + 1 + k) % C.length = j0.val := congrArg Fin.val hij
        rcases Nat.lt_or_ge (j0.val + 1 + k) C.length with h2 | h2
        · rw [Nat.mod_eq_of_lt h2] at h1; omega
        · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hedge : (C.edge i).val ≠ 0 := by
        intro h3
        exact hne (C.edges_distinct (Fin.ext (h3.trans hj0.symm)))
      have hinc := C.incident i
      rw [get_cons_ne_zero _ hedge] at hinc
      have hmem : L.get ⟨(C.edge i).val - 1, by
          have := (C.edge i).isLt; simp at this; omega⟩ ∈ L := List.get_mem _ _
      have hnext : (⟨((i.val + 1) % C.length), Nat.mod_lt _ hn⟩ : Fin C.length) =
          ⟨(j0.val + 1 + (k + 1)) % C.length, Nat.mod_lt _ hn⟩ := by
        apply Fin.ext
        simp only [i]
        rw [Nat.mod_add_mod]
        ring_nf
      rw [hnext] at hinc
      exact Relation.ReflTransGen.single ⟨_, hmem, hinc⟩
    have chain : ∀ k, k < C.length → R L (w 0) (w k) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih => intro hk; exact (ih (by omega)).trans (step k hk)
    have hend : w (C.length - 1) = C.vertex j0 := by
      simp only [w]
      congr 1
      apply Fin.ext
      simp only
      rw [show j0.val + 1 + (C.length - 1) = j0.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj0lt]
    have hR : R L (w 0) (C.vertex j0) := hend ▸ chain (C.length - 1) (by omega)
    have hinc := C.incident j0
    have he : (e :: L).get (C.edge j0) = e := by
      have : C.edge j0 = ⟨0, by simp⟩ := Fin.ext hj0
      rw [this]; rfl
    rw [he] at hinc
    have hw0 : C.vertex ⟨(j0.val + 1) % C.length, Nat.mod_lt _ hn⟩ = w 0 := rfl
    rw [hw0] at hinc
    rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact R_symm hR
    · rw [h1, h2]; exact hR
  · left
    push_neg at h0
    have hb : ∀ j, (C.edge j).val - 1 < L.length := by
      intro j; have := (C.edge j).isLt; simp at this; have := h0 j; omega
    refine ⟨ListCycle.mk C.length C.positive C.vertex (fun j => ⟨(C.edge j).val - 1, hb j⟩)
      C.vertices_distinct ?_ ?_⟩
    · intro a b hab
      apply C.edges_distinct
      apply Fin.ext
      have h1 := congrArg Fin.val hab
      simp only at h1
      have := h0 a; have := h0 b
      omega
    · intro i
      have hinc := C.incident i
      rw [get_cons_ne_zero _ (h0 i)] at hinc
      exact hinc

open Classical in
noncomputable def rk : List ActiveEdge → ℕ
  | [] => 0
  | e :: L => rk L + (if R L e.u e.v then 0 else 1)

theorem rk_le (L : List ActiveEdge) : rk L ≤ L.length := by
  induction L with
  | nil => simp [rk]
  | cons e L ih => simp only [rk, List.length_cons]; split_ifs <;> omega

theorem not_cyclic_nil : ¬ ListCyclic [] := by
  rintro ⟨C⟩
  exact (C.edge ⟨0, C.positive⟩).elim0

theorem cyclic_iff_rk (L : List ActiveEdge) : ListCyclic L ↔ rk L < L.length := by
  induction L with
  | nil => simp [rk, not_cyclic_nil]
  | cons e L ih =>
    simp only [rk, List.length_cons]
    by_cases h : R L e.u e.v
    · rw [if_pos h]
      have := rk_le L
      exact ⟨fun _ => by omega, fun _ => cyclic_cons_of_R h⟩
    · rw [if_neg h]
      constructor
      · intro hc
        rcases cyclic_cons_cases hc with h1 | h1
        · have := ih.1 h1; omega
        · exact absurd h1 h
      · intro hlt
        exact cyclic_cons_mono (ih.2 (by omega))

theorem card_image_eq_of_kernel {β γ : Type} [DecidableEq β] [DecidableEq γ] (S : Finset ℕ)
    (f : ℕ → β) (g : ℕ → γ) (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    (S.image f).card = (S.image g).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.image_insert, Finset.image_insert]
    have ih' := ih (fun x hx y hy =>
      h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    have hiff : f a ∈ S.image f ↔ g a ∈ S.image g := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, hxa⟩
        exact ⟨x, hx, (h x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self _ _)).1 hxa⟩
      · rintro ⟨x, hx, hxa⟩
        exact ⟨x, hx, (h x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self _ _)).2 hxa⟩
    by_cases hf : f a ∈ S.image f
    · rw [Finset.insert_eq_of_mem hf, Finset.insert_eq_of_mem (hiff.1 hf), ih']
    · rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem (mt hiff.2 hf), ih']

theorem R_nil {x y : ℕ} : R [] x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hbc _ => obtain ⟨e, he, _⟩ := hbc; simp at he
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem card_eq_rk_add (L : List ActiveEdge) : ∀ {β : Type} [DecidableEq β] (S : Finset ℕ)
    (φ : ℕ → β),
    listVertices L ⊆ S → (∀ x ∈ S, ∀ y ∈ S, φ x = φ y ↔ R L x y) →
    S.card = rk L + (S.image φ).card := by
  classical
  induction L with
  | nil =>
    intro β _ S φ _ hφ
    simp only [rk, zero_add]
    rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    exact R_nil.1 ((hφ x hx y hy).1 hxy)
  | cons e L ih =>
    intro β _ S φ hS hφ
    have hS' : listVertices L ⊆ S := fun x hx => hS (listVertices_cons_sub hx)
    have hv : e.v ∈ S := hS ev_mem
    have hu : e.u ∈ S := hS eu_mem
    let κ : ℕ → Finset ℕ := fun x => S.filter (fun y => R L x y)
    have hκ : ∀ x ∈ S, ∀ y ∈ S, κ x = κ y ↔ R L x y := by
      intro x hx y hy
      constructor
      · intro hxy
        have : y ∈ κ y := Finset.mem_filter.2 ⟨hy, Relation.ReflTransGen.refl⟩
        rw [← hxy] at this
        exact (Finset.mem_filter.1 this).2
      · intro hxy
        ext z
        simp only [κ, Finset.mem_filter]
        constructor
        · rintro ⟨hz, h1⟩; exact ⟨hz, (R_symm hxy).trans h1⟩
        · rintro ⟨hz, h1⟩; exact ⟨hz, hxy.trans h1⟩
    have IH := ih S κ hS' hκ
    simp only [rk]
    by_cases h : R L e.u e.v
    · rw [if_pos h, add_zero, IH]
      congr 1
      apply card_image_eq_of_kernel
      intro x hx y hy
      rw [hκ x hx y hy, hφ x hx y hy, R_cons_iff]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h1
        · exact (h1.trans h).trans h2
        · exact (h1.trans (R_symm h)).trans h2
    · rw [if_neg h]
      let ψ : ℕ → Finset ℕ := fun x => if R L x e.v then κ e.u else κ x
      have hψ : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y ↔ ψ x = ψ y := by
        intro x hx y hy
        rw [hφ x hx y hy, R_cons_iff]
        simp only [ψ]
        by_cases hx' : R L x e.v <;> by_cases hy' : R L y e.v
        · rw [if_pos hx', if_pos hy']
          exact iff_of_true (Or.inl (hx'.trans (R_symm hy'))) rfl
        · rw [if_pos hx', if_neg hy', hκ _ hu _ hy]
          constructor
          · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact absurd ((R_symm h1).trans hx') hy'
            · exact absurd (R_symm h2) hy'
            · exact h2
          · intro h1; exact Or.inr (Or.inr ⟨hx', h1⟩)
        · rw [if_neg hx', if_pos hy', hκ _ hx _ hu]
          constructor
          · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact absurd (h1.trans hy') hx'
            · exact h1
            · exact absurd h1 hx'
          · intro h1; exact Or.inr (Or.inl ⟨h1, R_symm hy'⟩)
        · rw [if_neg hx', if_neg hy', hκ _ hx _ hy]
          constructor
          · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact h1
            · exact absurd (R_symm h2) hy'
            · exact absurd h1 hx'
          · intro h1; exact Or.inl h1
      have hmem : κ e.v ∈ S.image κ := Finset.mem_image_of_mem _ hv
      have himg : S.image ψ = (S.image κ).erase (κ e.v) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [ψ]
          by_cases hx' : R L x e.v
          · rw [if_pos hx']
            refine ⟨fun h1 => h ((hκ _ hu _ hv).1 h1), e.u, hu, rfl⟩
          · rw [if_neg hx']
            exact ⟨fun h1 => hx' ((hκ _ hx _ hv).1 h1), x, hx, rfl⟩
        · rintro ⟨hne, x, hx, rfl⟩
          have hx' : ¬ R L x e.v := fun h1 => hne ((hκ _ hx _ hv).2 h1)
          exact ⟨x, hx, by simp only [ψ]; rw [if_neg hx']⟩
      rw [card_image_eq_of_kernel S φ ψ hψ, himg, Finset.card_erase_of_mem hmem, IH]
      have : 0 < (S.image κ).card := Finset.card_pos.2 ⟨_, hmem⟩
      omega

end AnalyzeRank
end GirthFiltering.RandomFiltering

open GirthFiltering.RandomFiltering in
theorem solution (L : List ActiveEdge) (φ : ℕ → ℕ)
    (hφ : ∀ x ∈ listVertices L, ∀ y ∈ listVertices L,
      φ x = φ y ↔ Relation.ReflTransGen (listAdj L) x y) :
    ListCyclic L ↔ (listVertices L).card - ((listVertices L).image φ).card < L.length := by
  have h := AnalyzeRank.card_eq_rk_add L (listVertices L) φ (fun _ h => h) hφ
  rw [AnalyzeRank.cyclic_iff_rk]
  omega
