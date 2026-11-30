-- Prove2me | solution 1 for TwoOptAllExp.TSP.tour_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:42:12.364129+00:00
-- url     : https://prove2.me/submissions/dcad9eef-cc8e-4e1a-b648-57c7bebd91bd

import Mathlib
import Theorems.hex_0c.hex_4e.Thm_TwoOptAllExp_TSP_tourOf_isTour
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Theorems.hex_8e.hex_18.Thm_TwoOptAllExp_TSP_statesOf_tourOf
import Theorems.hex_91.hex_7e.Thm_TwoOptAllExp_TSP_tau0_eq
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

namespace TwoOptAllExp.TSP
open Pt

/-- Pt-level data of a tour. -/
structure StrFData (n : ℕ) (R : Finset (Sym2 Pt)) : Prop where
  adj : ∀ u v, s(u, v) ∈ R → (wtP n u v).isSome
  deg : ∀ v, IsVertex n v = true → (R.filter (fun e => v ∈ e)).card = 2
  vert : ∀ e ∈ R, ∀ p ∈ e, IsVertex n p = true
  nodiag : ∀ e ∈ R, ¬ e.IsDiag
  cut : ∀ S : Finset Pt, (∀ p ∈ S, IsVertex n p = true) → S.Nonempty →
    (∃ p, IsVertex n p = true ∧ p ∉ S) → ∃ x ∈ S, ∃ y, y ∉ S ∧ s(x, y) ∈ R

theorem strF_mem_raw {n : ℕ} {H : Finset (Sym2 (Vtx n))} {u v : Pt} (h : s(u, v) ∈ raw H) :
    ∃ x y : Vtx n, x.1 = u ∧ y.1 = v ∧ s(x, y) ∈ H := by
  unfold raw at h
  rw [Finset.mem_image] at h
  obtain ⟨e, he, hm⟩ := h
  induction e using Sym2.ind with
  | h x y =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, y, h1, h2, he⟩
    · exact ⟨y, x, h2, h1, by rw [Sym2.eq_swap]; exact he⟩

theorem strF_data {n : ℕ} (hn : 1 ≤ n) {H : Finset (Sym2 (Vtx n))} (hH : IsTourOf (G n) H) :
    StrFData n (raw H) where
  adj := by
    intro u v h
    obtain ⟨x, y, rfl, rfl, hxy⟩ := strF_mem_raw h
    have := hH.subset _ hxy
    rw [SimpleGraph.mem_edgeSet, G_adj_iff n hn] at this
    exact this
  deg := by
    intro v hv
    set w : Vtx n := ⟨v, mem_vertices_iff.2 hv⟩
    have : (raw H).filter (fun e => v ∈ e) = (H.filter (fun e => w ∈ e)).image (Sym2.map Subtype.val) := by
      ext e
      simp only [raw, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, hv'⟩
        refine ⟨e', ⟨he', ?_⟩, rfl⟩
        rw [Sym2.mem_map] at hv'
        obtain ⟨b, hb, hbv⟩ := hv'
        have : b = w := Subtype.ext hbv
        rw [← this]; exact hb
      · rintro ⟨e', ⟨he', hw⟩, rfl⟩
        exact ⟨⟨e', he', rfl⟩, Sym2.mem_map.2 ⟨w, hw, rfl⟩⟩
    rw [this, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    exact hH.deg w
  vert := by
    intro e he p hp
    simp only [raw, Finset.mem_image] at he
    obtain ⟨e', _, rfl⟩ := he
    rw [Sym2.mem_map] at hp
    obtain ⟨b, _, rfl⟩ := hp
    exact mem_vertices_iff.1 b.2
  nodiag := by
    intro e he
    simp only [raw, Finset.mem_image] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [Sym2.isDiag_map Subtype.val_injective]
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ (hH.subset _ he')
  cut := by
    intro S hS hne hout
    let S' : Finset (Vtx n) := Finset.univ.filter (fun x => x.1 ∈ S)
    obtain ⟨p, hp⟩ := hne
    obtain ⟨q, hqv, hq⟩ := hout
    have h1 : S'.Nonempty := ⟨⟨p, mem_vertices_iff.2 (hS p hp)⟩, by simp [S', hp]⟩
    have h2 : S' ≠ Finset.univ := by
      intro h
      have : (⟨q, mem_vertices_iff.2 hqv⟩ : Vtx n) ∈ S' := by rw [h]; exact Finset.mem_univ _
      simp [S'] at this
      exact hq this
    obtain ⟨x, hx, y, hy, hxy⟩ := hH.cut S' h1 h2
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact ⟨x.1, hx, y.1, hy, (mem_raw_mk x y).2 hxy⟩

section generic
variable {n : ℕ} {R : Finset (Sym2 Pt)}

theorem StrFData.ne (D : StrFData n R) {u v : Pt} (h : s(u, v) ∈ R) : u ≠ v := by
  intro huv; subst huv; exact D.nodiag _ h (Sym2.mk_isDiag_iff.2 rfl)

theorem StrFData.vl (D : StrFData n R) {u v : Pt} (h : s(u, v) ∈ R) : IsVertex n u = true :=
  D.vert _ h u (Sym2.mem_mk_left u v)

theorem StrFData.vr (D : StrFData n R) {u v : Pt} (h : s(u, v) ∈ R) : IsVertex n v = true :=
  D.vert _ h v (Sym2.mem_mk_right u v)

theorem strF_comm {u v : Pt} : s(u, v) ∈ R ↔ s(v, u) ∈ R := by rw [Sym2.eq_swap]

theorem StrFData.three (D : StrFData n R) {v a b c : Pt} (ha : s(v, a) ∈ R) (hb : s(v, b) ∈ R)
    (hc : s(v, c) ∈ R) (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra hcon
  push Not at hcon
  have hv := D.vl ha
  have hsub : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 Pt)) ⊆ R.filter (fun e => v ∈ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp_all
  have h3 : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 Pt)).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact hab h
      · exact D.ne ha (h2.symm ▸ h1 ▸ rfl) |>.elim
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact hcon.1 h.symm
      · exact D.ne ha h2.symm
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact hcon.2 h.symm
      · exact D.ne hb h2.symm
  have := Finset.card_le_card hsub
  rw [h3, D.deg v hv] at this
  omega

theorem StrFData.two (D : StrFData n R) {v : Pt} (hv : IsVertex n v = true) :
    ∃ a b, a ≠ b ∧ s(v, a) ∈ R ∧ s(v, b) ∈ R := by
  have h := D.deg v hv
  rw [Finset.card_eq_two] at h
  obtain ⟨e1, e2, hne, heq⟩ := h
  have h1 : e1 ∈ R.filter (fun e => v ∈ e) := by rw [heq]; simp
  have h2 : e2 ∈ R.filter (fun e => v ∈ e) := by rw [heq]; simp
  simp only [Finset.mem_filter] at h1 h2
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 h1.2
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 h2.2
  exact ⟨a, b, fun h => hne (h ▸ rfl), h1.1, h2.1⟩

/-- Given one neighbour, there is exactly one other. -/
theorem StrFData.other (D : StrFData n R) {v a : Pt} (ha : s(v, a) ∈ R) :
    ∃ b, b ≠ a ∧ s(v, b) ∈ R ∧ ∀ c, s(v, c) ∈ R → c = a ∨ c = b := by
  obtain ⟨x, y, hxy, hx, hy⟩ := D.two (D.vl ha)
  rcases D.three hx hy ha hxy with rfl | rfl
  · exact ⟨y, Ne.symm hxy, hy, fun c hc => D.three hx hy hc hxy⟩
  · exact ⟨x, hxy, hx, fun c hc => (D.three hx hy hc hxy).symm⟩

/-- Exactly two known neighbours: any neighbour is one of them. -/
theorem StrFData.only (D : StrFData n R) {v a b c : Pt} (ha : s(v, a) ∈ R) (hb : s(v, b) ∈ R)
    (hab : a ≠ b) (hc : s(v, c) ∈ R) : c = a ∨ c = b := D.three ha hb hc hab

theorem StrFData.closed (D : StrFData n R) (S : Finset Pt) (hS : ∀ p ∈ S, IsVertex n p = true)
    (hne : S.Nonempty) (hout : ∃ p, IsVertex n p = true ∧ p ∉ S)
    (hcl : ∀ x ∈ S, ∀ y, s(x, y) ∈ R → y ∈ S) : False := by
  obtain ⟨x, hx, y, hy, hxy⟩ := D.cut S hS hne hout
  exact hy (hcl x hx y hxy)

end generic

/-! ### Parity -/

/-- The crossing predicate. -/
def strFCross (L : Finset Pt) (e : Sym2 Pt) : Prop := ∃ x ∈ e, x ∈ L ∧ ∃ y ∈ e, y ∉ L

open Classical in
theorem strF_parity (R : Finset (Sym2 Pt)) (hnd : ∀ e ∈ R, ¬ e.IsDiag) (L : Finset Pt)
    (hdeg : ∀ v ∈ L, (R.filter (fun e => v ∈ e)).card = 2) :
    Even (R.filter (fun e => strFCross L e)).card := by
  have key : ∀ e ∈ R, (L.filter (fun v => v ∈ e)).card =
      (if strFCross L e then 1 else 0) + 2 * (if (∀ x ∈ e, x ∈ L) then 1 else 0) := by
    intro e he
    have hnd' := hnd e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun h => hnd' (by simp [h])
      have h1 : L.filter (fun v => v ∈ s(a, b)) = L.filter (fun v => v = a) ∪ L.filter (fun v => v = b) := by
        ext v; simp [Sym2.mem_iff, and_or_left]
      have h2 : Disjoint (L.filter (fun v => v = a)) (L.filter (fun v => v = b)) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; exact hab (h1 ▸ h2)
      rw [h1, Finset.card_union_of_disjoint h2, Finset.filter_eq', Finset.filter_eq']
      unfold strFCross
      by_cases ha : a ∈ L <;> by_cases hb : b ∈ L <;> simp [ha, hb, Sym2.mem_iff]
  have hsum : ∑ v ∈ L, (R.filter (fun e => v ∈ e)).card = ∑ e ∈ R, (L.filter (fun v => v ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hdeg, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_filter] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  rw [Nat.even_iff]; omega

/-! ### Explicit neighbourhoods -/

theorem strF_cross {n i : ℕ} {x y : Pt} (h : (wtP n x y).isSome) (hx : x.2 ≤ i) (hy : i + 1 ≤ y.2) :
    (x = (Kind.A, i) ∨ x = (Kind.A1, i) ∨ x = (Kind.B, i) ∨ x = (Kind.B1, i)) ∧ y.2 = i + 1 := by
  obtain ⟨k, a⟩ := x
  obtain ⟨k', b⟩ := y
  simp only at hx hy
  cases k <;> cases k' <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbA2 {n i : ℕ} {u : Pt} (h : (wtP n (Kind.A2, i) u).isSome) :
    u = (Kind.A, i) ∨ u = (Kind.A1, i) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbB2 {n i : ℕ} {u : Pt} (h : (wtP n (Kind.B2, i) u).isSome) :
    u = (Kind.B, i) ∨ u = (Kind.B1, i) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbC2 {n i : ℕ} {u : Pt} (h : (wtP n (Kind.C2, i) u).isSome) :
    u = (Kind.C, i) ∨ u = (Kind.C1, i) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbD2 {n i : ℕ} {u : Pt} (h : (wtP n (Kind.D2, i) u).isSome) :
    u = (Kind.D, i) ∨ u = (Kind.D1, i) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

/-- low neighbours of `A_i` / `A'_i`, `i ≥ 1` -/
theorem strF_nbA_low {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.A, i) u).isSome) (hu : u.2 ≤ i) :
    u = (Kind.A2, i) ∨ u = (Kind.D, i) ∨ u = (Kind.C1, i) ∨ u = (Kind.A, i - 1) ∨ u = (Kind.A1, i - 1) := by
  obtain ⟨k, j⟩ := u
  simp only at hu
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbA1_low {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.A1, i) u).isSome) (hu : u.2 ≤ i) :
    u = (Kind.A2, i) ∨ u = (Kind.D, i) ∨ u = (Kind.A, i - 1) ∨ u = (Kind.A1, i - 1) := by
  obtain ⟨k, j⟩ := u
  simp only at hu
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbB_low {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.B, i) u).isSome) (hu : u.2 ≤ i) :
    u = (Kind.B2, i) ∨ u = (Kind.E, i) ∨ u = (Kind.B1, i - 1) := by
  obtain ⟨k, j⟩ := u
  simp only at hu
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbB1_low {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.B1, i) u).isSome) (hu : u.2 ≤ i) :
    u = (Kind.B2, i) ∨ u = (Kind.E, i) ∨ u = (Kind.C, i) ∨ u = (Kind.D1, i) ∨ u = (Kind.B, i - 1) ∨
      u = (Kind.B1, i - 1) := by
  obtain ⟨k, j⟩ := u
  simp only at hu
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

/-- low neighbours of the layer-0 terminals -/
theorem strF_nb0_low {n : ℕ} {k : Kind} (hk : k = Kind.A ∨ k = Kind.A1 ∨ k = Kind.B ∨ k = Kind.B1) {u : Pt}
    (h : (wtP n (k, 0) u).isSome) (hu : u.2 ≤ 0) :
    u = (Kind.A2, 0) ∨ u = (Kind.B2, 0) ∨ u = (Kind.C, 0) ∨ u = (Kind.C1, 0) := by
  obtain ⟨k', j⟩ := u
  simp only at hu
  rcases hk with rfl | rfl | rfl | rfl <;>
  cases k' <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

/-- high neighbours of the A-terminals of layer `j` -/
theorem strF_nbA_high {n j : ℕ} {k : Kind} (hk : k = Kind.A ∨ k = Kind.A1) {u : Pt}
    (h : (wtP n (k, j) u).isSome) (hu : j + 1 ≤ u.2) :
    (j + 1 < n ∧ (u = (Kind.A, j + 1) ∨ u = (Kind.A1, j + 1) ∨ u = (Kind.C1, j + 1) ∨ u = (Kind.D, j + 1))) ∨
      (j + 1 = n ∧ u = (Kind.C, n)) := by
  obtain ⟨k', b⟩ := u
  simp only at hu
  rcases hk with rfl | rfl <;>
  cases k' <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbB_high {n j : ℕ} {k : Kind} (hk : k = Kind.B ∨ k = Kind.B1) {u : Pt}
    (h : (wtP n (k, j) u).isSome) (hu : j + 1 ≤ u.2) :
    (j + 1 < n ∧ (u = (Kind.B, j + 1) ∨ u = (Kind.B1, j + 1) ∨ u = (Kind.C, j + 1) ∨ u = (Kind.E, j + 1) ∨
      u = (Kind.D1, j + 1))) ∨ (j + 1 = n ∧ u = (Kind.C, n)) := by
  obtain ⟨k', b⟩ := u
  simp only at hu
  rcases hk with rfl | rfl <;>
  cases k' <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbC1 {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.C1, i) u).isSome) :
    u = (Kind.C2, i) ∨ u = (Kind.A, i) ∨ u = (Kind.A, i - 1) ∨ u = (Kind.A1, i - 1) ∨ u = (Kind.D, i) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbD {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.D, i) u).isSome) :
    u = (Kind.D2, i) ∨ u = (Kind.A, i) ∨ u = (Kind.A1, i) ∨ u = (Kind.A, i - 1) ∨ u = (Kind.A1, i - 1) ∨
      u = (Kind.C1, i) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbC {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) {u : Pt} (h : (wtP n (Kind.C, i) u).isSome) :
    u = (Kind.C2, i) ∨ u = (Kind.E, i) ∨ u = (Kind.B1, i) ∨ u = (Kind.B, i - 1) ∨ u = (Kind.B1, i - 1) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbD1 {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.D1, i) u).isSome) :
    u = (Kind.D2, i) ∨ u = (Kind.E, i) ∨ u = (Kind.B1, i) ∨ u = (Kind.B, i - 1) ∨ u = (Kind.B1, i - 1) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbE {n i : ℕ} (hi : 1 ≤ i) {u : Pt} (h : (wtP n (Kind.E, i) u).isSome) :
    u = (Kind.C, i) ∨ u = (Kind.D1, i) ∨ u = (Kind.B, i) ∨ u = (Kind.B1, i) ∨ u = (Kind.B, i - 1) ∨
      u = (Kind.B1, i - 1) := by
  obtain ⟨k, j⟩ := u
  cases k <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbC0 {n : ℕ} (hn : 1 ≤ n) {k : Kind} (hk : k = Kind.C ∨ k = Kind.C1) {u : Pt}
    (h : (wtP n (k, 0) u).isSome) :
    u = (Kind.C2, 0) ∨ u = (Kind.A, 0) ∨ u = (Kind.A1, 0) ∨ u = (Kind.B, 0) ∨ u = (Kind.B1, 0) := by
  obtain ⟨k', j⟩ := u
  rcases hk with rfl | rfl <;>
  cases k' <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

theorem strF_nbCn {n : ℕ} (hn : 1 ≤ n) {u : Pt} (h : (wtP n (Kind.C, n) u).isSome) :
    u = (Kind.A, n - 1) ∨ u = (Kind.A1, n - 1) ∨ u = (Kind.B, n - 1) ∨ u = (Kind.B1, n - 1) := by
  obtain ⟨k', j⟩ := u
  cases k' <;> simp [wtP, wtO] at h ⊢
  all_goals (first | omega | (split_ifs at h <;> (try simp at h) <;> omega))

/-! ### Terminals and the layer cut -/

section term
variable {n : ℕ} {R : Finset (Sym2 Pt)}

theorem StrFData.both (D : StrFData n R) {v p q : Pt} (hv : IsVertex n v = true)
    (h : ∀ u, s(v, u) ∈ R → u = p ∨ u = q) : s(v, p) ∈ R ∧ s(v, q) ∈ R := by
  obtain ⟨a, b, hab, ha, hb⟩ := D.two hv
  rcases h a ha with rfl | rfl <;> rcases h b hb with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨ha, hb⟩
  · exact ⟨hb, ha⟩
  · exact absurd rfl hab

theorem StrFData.adjc (D : StrFData n R) {u v : Pt} (h : s(u, v) ∈ R) : (wtP n v u).isSome :=
  D.adj v u (strF_comm.1 h)

theorem StrFData.midA (D : StrFData n R) {i : ℕ} (hi : i < n) :
    s((Kind.A, i), (Kind.A2, i)) ∈ R ∧ s((Kind.A1, i), (Kind.A2, i)) ∈ R := by
  have := D.both (v := (Kind.A2, i)) (by simp [IsVertex, hi]) (fun u hu => strF_nbA2 (D.adj _ _ hu))
  exact ⟨strF_comm.1 this.1, strF_comm.1 this.2⟩

theorem StrFData.midB (D : StrFData n R) {i : ℕ} (hi : i < n) :
    s((Kind.B, i), (Kind.B2, i)) ∈ R ∧ s((Kind.B1, i), (Kind.B2, i)) ∈ R := by
  have := D.both (v := (Kind.B2, i)) (by simp [IsVertex, hi]) (fun u hu => strF_nbB2 (D.adj _ _ hu))
  exact ⟨strF_comm.1 this.1, strF_comm.1 this.2⟩

theorem StrFData.midC (D : StrFData n R) {i : ℕ} (hi : i < n) :
    s((Kind.C2, i), (Kind.C, i)) ∈ R ∧ s((Kind.C2, i), (Kind.C1, i)) ∈ R :=
  D.both (v := (Kind.C2, i)) (by simp [IsVertex, hi]) (fun u hu => strF_nbC2 (D.adj _ _ hu))

theorem StrFData.midD (D : StrFData n R) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) :
    s((Kind.D2, i), (Kind.D, i)) ∈ R ∧ s((Kind.D2, i), (Kind.D1, i)) ∈ R :=
  D.both (v := (Kind.D2, i)) (by simp [IsVertex, hi, hi1]) (fun u hu => strF_nbD2 (D.adj _ _ hu))

/-- `t` has a neighbour of index `≤ i` other than its interface middle `m`. -/
def strFdn (R : Finset (Sym2 Pt)) (i : ℕ) (t m : Pt) : Prop := ∃ w, w.2 ≤ i ∧ w ≠ m ∧ s(t, w) ∈ R
/-- `t` has a neighbour of index `> i`. -/
def strFup (R : Finset (Sym2 Pt)) (i : ℕ) (t : Pt) : Prop := ∃ w, i + 1 ≤ w.2 ∧ s(t, w) ∈ R

theorem StrFData.term (D : StrFData n R) {i : ℕ} {t m : Pt} (htm : s(t, m) ∈ R) (hm : m.2 ≤ i) :
    (strFdn R i t m ↔ ¬ strFup R i t) ∧
    (strFdn R i t m → ∀ u, s(t, u) ∈ R → u.2 ≤ i) ∧
    (strFup R i t → ∀ u, s(t, u) ∈ R → u = m ∨ i + 1 ≤ u.2) := by
  obtain ⟨o, hom, hto, hall⟩ := D.other htm
  by_cases ho : o.2 ≤ i
  · have hdn : strFdn R i t m := ⟨o, ho, hom, hto⟩
    have hnup : ¬ strFup R i t := by
      rintro ⟨w, hw, htw⟩
      rcases hall w htw with rfl | rfl <;> omega
    refine ⟨⟨fun _ => hnup, fun _ => hdn⟩, fun _ u hu => ?_, fun h => absurd h hnup⟩
    rcases hall u hu with rfl | rfl <;> assumption
  · have hup : strFup R i t := ⟨o, by omega, hto⟩
    have hndn : ¬ strFdn R i t m := by
      rintro ⟨w, hw, hwm, htw⟩
      rcases hall w htw with rfl | rfl
      · exact hwm rfl
      · exact ho hw
    refine ⟨⟨fun h => absurd h hndn, fun h => absurd hup h⟩, fun h => absurd h hndn, fun _ u hu => ?_⟩
    rcases hall u hu with rfl | rfl
    · left; rfl
    · right; omega

open Classical in
theorem StrFData.cut_card (D : StrFData n R) {i : ℕ} (hi : i < n) :
    (R.filter (fun e => strFCross ((vertices n).filter (fun p => p.2 ≤ i)) e)).card =
      (if strFup R i (Kind.A, i) then 1 else 0) + ((if strFup R i (Kind.A1, i) then 1 else 0) +
      ((if strFup R i (Kind.B, i) then 1 else 0) + (if strFup R i (Kind.B1, i) then 1 else 0))) := by
  set L := (vertices n).filter (fun p => p.2 ≤ i) with hL
  have memL : ∀ p, p ∈ L ↔ IsVertex n p = true ∧ p.2 ≤ i := by
    intro p; simp [hL, mem_vertices_iff]
  let T : Finset Pt := {(Kind.A, i), (Kind.A1, i), (Kind.B, i), (Kind.B1, i)}
  let piece : Pt → Finset (Sym2 Pt) := fun t => R.filter (fun e => t ∈ e ∧ ∃ y ∈ e, i + 1 ≤ y.2)
  have hT : ∀ t ∈ T, t.2 = i ∧ IsVertex n t = true := by
    intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [IsVertex, hi]
  have heq : R.filter (fun e => strFCross L e) = T.biUnion piece := by
    ext e
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [piece, Finset.mem_filter, strFCross]
    constructor
    · rintro ⟨he, x, hxe, hxL, y, hye, hyL⟩
      have hyv := D.vert e he y hye
      rw [memL] at hxL hyL
      have hy : i + 1 ≤ y.2 := by by_contra h; exact hyL ⟨hyv, by omega⟩
      have hxy : x ≠ y := by rintro rfl; omega
      have he' : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).1 ⟨hxe, hye⟩
      subst he'
      have hc := strF_cross (D.adj _ _ he) hxL.2 hy
      refine ⟨x, ?_, he, hxe, y, hye, hy⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton]
      exact hc.1
    · rintro ⟨t, ht, he, hte, y, hye, hy⟩
      obtain ⟨ht1, ht2⟩ := hT t ht
      refine ⟨he, t, hte, (memL t).2 ⟨ht2, by omega⟩, y, hye, ?_⟩
      rw [memL]; omega
  have hdisj : (T : Set Pt).PairwiseDisjoint piece := by
    intro t ht t' ht' htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [piece, Finset.mem_filter] at he he'
    obtain ⟨_, hte, y, hye, hy⟩ := he
    obtain ⟨_, hte', _⟩ := he'
    have h1 := (hT t ht).1
    have h2 := (hT t' ht').1
    have he2 : e = s(t, t') := (Sym2.mem_and_mem_iff htt').1 ⟨hte, hte'⟩
    subst he2
    rcases Sym2.mem_iff.1 hye with rfl | rfl <;> omega
  have hpiece : ∀ t ∈ T, (piece t).card = if strFup R i t then 1 else 0 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := hT t ht
    split_ifs with hup
    · obtain ⟨w, hw, htw⟩ := hup
      rw [Finset.card_eq_one]
      refine ⟨s(t, w), ?_⟩
      ext e
      simp only [piece, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hte, y, hye, hy⟩
        have hty : t ≠ y := by rintro rfl; omega
        have he2 : e = s(t, y) := (Sym2.mem_and_mem_iff hty).1 ⟨hte, hye⟩
        subst he2
        obtain ⟨o, hoy, hto, hall⟩ := D.other he
        rcases hall w htw with rfl | rfl
        · rfl
        · -- t has neighbours y and o = w ... w = o; then y, w both high; use the middle
          exfalso
          -- t has a middle neighbour of index i
          have hmid : ∃ m, m.2 ≤ i ∧ s(t, m) ∈ R := by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · exact ⟨_, le_refl _, (D.midA hi).1⟩
            · exact ⟨_, le_refl _, (D.midA hi).2⟩
            · exact ⟨_, le_refl _, (D.midB hi).1⟩
            · exact ⟨_, le_refl _, (D.midB hi).2⟩
          obtain ⟨m, hm, htm⟩ := hmid
          rcases hall m htm with rfl | rfl <;> omega
      · rintro rfl
        exact ⟨htw, Sym2.mem_mk_left _ _, w, Sym2.mem_mk_right _ _, hw⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [piece, Finset.mem_filter] at he
      obtain ⟨he, hte, y, hye, hy⟩ := he
      have hty : t ≠ y := by rintro rfl; omega
      have he2 : e = s(t, y) := (Sym2.mem_and_mem_iff hty).1 ⟨hte, hye⟩
      subst he2
      exact hup ⟨y, hy, he⟩
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hpiece]
  simp only [T]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]

/-- Closed-set contradiction for the layer cut. -/
theorem StrFData.cut_closed (D : StrFData n R) {i : ℕ} (hi : i < n) (rmA rmB : Bool)
    (hA1 : rmA = true → strFup R i (Kind.A, i) ∧ strFup R i (Kind.A1, i))
    (hA2 : rmA = false → ¬ strFup R i (Kind.A, i) ∧ ¬ strFup R i (Kind.A1, i))
    (hB1 : rmB = true → strFup R i (Kind.B, i) ∧ strFup R i (Kind.B1, i))
    (hB2 : rmB = false → ¬ strFup R i (Kind.B, i) ∧ ¬ strFup R i (Kind.B1, i)) : False := by
  have tA := D.term (i := i) (D.midA hi).1 (le_refl _)
  have tA' := D.term (i := i) (D.midA hi).2 (le_refl _)
  have tB := D.term (i := i) (D.midB hi).1 (le_refl _)
  have tB' := D.term (i := i) (D.midB hi).2 (le_refl _)
  let S : Finset Pt := (vertices n).filter (fun p => p.2 ≤ i ∧
    ¬(rmA = true ∧ (p = (Kind.A, i) ∨ p = (Kind.A2, i) ∨ p = (Kind.A1, i))) ∧
    ¬(rmB = true ∧ (p = (Kind.B, i) ∨ p = (Kind.B2, i) ∨ p = (Kind.B1, i))))
  have memS : ∀ p, p ∈ S ↔ IsVertex n p = true ∧ p.2 ≤ i ∧
      ¬(rmA = true ∧ (p = (Kind.A, i) ∨ p = (Kind.A2, i) ∨ p = (Kind.A1, i))) ∧
      ¬(rmB = true ∧ (p = (Kind.B, i) ∨ p = (Kind.B2, i) ∨ p = (Kind.B1, i))) := by
    intro p; simp only [S, Finset.mem_filter, mem_vertices_iff]
  apply D.closed S (fun p hp => ((memS p).1 hp).1) ⟨(Kind.C, i), (memS _).2 ⟨by simp [IsVertex]; omega, le_refl _, by simp, by simp⟩⟩
    ⟨(Kind.C, n), by simp [IsVertex], fun h => by have := ((memS _).1 h).2.1; simp at this; omega⟩
  intro x hx y hxy
  obtain ⟨hxv, hxi, hxa, hxb⟩ := (memS x).1 hx
  have hyv := D.vr hxy
  by_cases hy : i + 1 ≤ y.2
  · exfalso
    have hc := (strF_cross (D.adj _ _ hxy) hxi hy).1
    have hup : strFup R i x := ⟨y, hy, hxy⟩
    rcases hc with rfl | rfl | rfl | rfl
    · cases rmA
      · exact (hA2 rfl).1 hup
      · exact hxa ⟨rfl, by simp⟩
    · cases rmA
      · exact (hA2 rfl).2 hup
      · exact hxa ⟨rfl, by simp⟩
    · cases rmB
      · exact (hB2 rfl).1 hup
      · exact hxb ⟨rfl, by simp⟩
    · cases rmB
      · exact (hB2 rfl).2 hup
      · exact hxb ⟨rfl, by simp⟩
  · rw [memS]
    refine ⟨hyv, by omega, ?_, ?_⟩
    · rintro ⟨hr, hy' | hy' | hy'⟩ <;> subst hy'
      · rcases (tA.2.2 (hA1 hr).1 x (strF_comm.1 hxy)) with rfl | h
        · exact hxa ⟨hr, by simp⟩
        · omega
      · rcases strF_nbA2 (D.adj _ _ (strF_comm.1 hxy)) with rfl | rfl <;> exact hxa ⟨hr, by simp⟩
      · rcases (tA'.2.2 (hA1 hr).2 x (strF_comm.1 hxy)) with rfl | h
        · exact hxa ⟨hr, by simp⟩
        · omega
    · rintro ⟨hr, hy' | hy' | hy'⟩ <;> subst hy'
      · rcases (tB.2.2 (hB1 hr).1 x (strF_comm.1 hxy)) with rfl | h
        · exact hxb ⟨hr, by simp⟩
        · omega
      · rcases strF_nbB2 (D.adj _ _ (strF_comm.1 hxy)) with rfl | rfl <;> exact hxb ⟨hr, by simp⟩
      · rcases (tB'.2.2 (hB1 hr).2 x (strF_comm.1 hxy)) with rfl | h
        · exact hxb ⟨hr, by simp⟩
        · omega

/-- **Layer cut**: exactly one of `A_i, A'_i` and exactly one of `B_i, B'_i` leaves upward. -/
theorem StrFData.cutAB (D : StrFData n R) {i : ℕ} (hi : i < n) :
    (¬ strFup R i (Kind.A, i) ↔ strFup R i (Kind.A1, i)) ∧
      (¬ strFup R i (Kind.B, i) ↔ strFup R i (Kind.B1, i)) := by
  classical
  have hev := strF_parity R D.nodiag ((vertices n).filter (fun p => p.2 ≤ i))
    (fun v hv => D.deg v (by simp [mem_vertices_iff] at hv; exact hv.1))
  rw [D.cut_card hi, Nat.even_iff] at hev
  by_cases ha : strFup R i (Kind.A, i) <;> by_cases ha' : strFup R i (Kind.A1, i) <;>
    by_cases hb : strFup R i (Kind.B, i) <;> by_cases hb' : strFup R i (Kind.B1, i) <;>
    simp only [ha, ha', hb, hb', if_true, if_false] at hev
  all_goals first
    | omega
    | tauto
    | exact (D.cut_closed hi true true (fun _ => ⟨ha, ha'⟩) (by simp) (fun _ => ⟨hb, hb'⟩) (by simp)).elim
    | exact (D.cut_closed hi true false (fun _ => ⟨ha, ha'⟩) (by simp) (by simp) (fun _ => ⟨hb, hb'⟩)).elim
    | exact (D.cut_closed hi false true (by simp) (fun _ => ⟨ha, ha'⟩) (fun _ => ⟨hb, hb'⟩) (by simp)).elim
    | exact (D.cut_closed hi false false (by simp) (fun _ => ⟨ha, ha'⟩) (by simp) (fun _ => ⟨hb, hb'⟩)).elim

end term

/-! ### Generic gadget matchings -/

section gadget
variable {n : ℕ} {R : Finset (Sym2 Pt)}

theorem StrFData.full (D : StrFData n R) {v m1 m2 w : Pt} (h1 : s(v, m1) ∈ R) (h2 : s(v, m2) ∈ R)
    (h12 : m1 ≠ m2) (hw : s(v, w) ∈ R) (hw1 : w ≠ m1) (hw2 : w ≠ m2) : False := by
  rcases D.three h1 h2 hw h12 with h | h <;> contradiction

theorem StrFData.upper (D : StrFData n R) {d c a x oa ox md mc ma mx : Pt}
    (hd : s(d, md) ∈ R) (hc : s(c, mc) ∈ R) (ha : s(a, ma) ∈ R) (hx : s(x, mx) ∈ R)
    (hdN : ∀ u, s(d, u) ∈ R → u = md ∨ u = c ∨ u = a ∨ u = x ∨ u = oa ∨ u = ox)
    (hcN : ∀ u, s(c, u) ∈ R → u = mc ∨ u = d ∨ u = a ∨ u = x ∨ u = oa ∨ u = ox)
    (hxO : ∃ u, u ≠ mx ∧ s(x, u) ∈ R ∧ (u = d ∨ u = c ∨ u = a ∨ u = oa))
    (hoa : s(oa, d) ∉ R ∧ s(oa, c) ∉ R ∧ s(oa, x) ∉ R)
    (hox : s(ox, d) ∉ R ∧ s(ox, c) ∉ R ∧ s(ox, a) ∉ R)
    (hdc : d ≠ c) (hda : d ≠ a) (hdx : d ≠ x) (hca : c ≠ a) (hcx : c ≠ x) (hax : a ≠ x)
    (hmd : md ≠ c ∧ md ≠ a ∧ md ≠ x) (hmc : mc ≠ d ∧ mc ≠ a ∧ mc ≠ x)
    (hma : ma ≠ d ∧ ma ≠ c ∧ ma ≠ x) (hmx : mx ≠ d ∧ mx ≠ c ∧ mx ≠ a) :
    (s(d, c) ∈ R ∧ s(x, a) ∈ R) ∨ (s(d, a) ∈ R ∧ s(c, x) ∈ R) ∨ (s(d, x) ∈ R ∧ s(c, a) ∈ R) := by
  obtain ⟨p, hpm, hdp, hpall⟩ := D.other hd
  have hp : p = c ∨ p = a ∨ p = x := by
    rcases hdN p hdp with h | h | h | h | h | h
    · exact absurd h hpm
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · subst h; exact absurd (strF_comm.1 hdp) hoa.1
    · subst h; exact absurd (strF_comm.1 hdp) hox.1
  obtain ⟨q, hqm, hcq, hqall⟩ := D.other hc
  have hq : q = d ∨ q = a ∨ q = x := by
    rcases hcN q hcq with h | h | h | h | h | h
    · exact absurd h hqm
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · subst h; exact absurd (strF_comm.1 hcq) hoa.2.1
    · subst h; exact absurd (strF_comm.1 hcq) hox.2.1
  rcases hp with rfl | rfl | rfl
  · -- d ~ c ; show x ~ a
    left; refine ⟨hdp, ?_⟩
    obtain ⟨u, hum, hxu, hu⟩ := hxO
    rcases hu with rfl | rfl | rfl | rfl
    · exact (D.full hd hdp hpm.symm (strF_comm.1 hxu) hmd.2.2.symm hcx.symm).elim
    · exact (D.full hc (strF_comm.1 hdp) hmc.1 (strF_comm.1 hxu) hmc.2.2.symm hdx.symm).elim
    · exact hxu
    · exact absurd (strF_comm.1 hxu) hoa.2.2
  · -- d ~ a ; show c ~ x
    right; left; refine ⟨hdp, ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact (D.full hd hdp hpm.symm (strF_comm.1 hcq) hmd.1.symm hca).elim
    · exact (D.full ha (strF_comm.1 hdp) hma.1 (strF_comm.1 hcq) hma.2.1.symm hdc.symm).elim
    · exact hcq
  · -- d ~ x ; show c ~ a
    right; right; refine ⟨hdp, ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact (D.full hd hdp hpm.symm (strF_comm.1 hcq) hmd.1.symm hcx).elim
    · exact hcq
    · exact (D.full hx (strF_comm.1 hdp) hmx.1 (strF_comm.1 hcq) hmx.2.1.symm hdc.symm).elim

theorem StrFData.f0 (D : StrFData n R) {c0 c1 a b oa ob m ma mb : Pt}
    (hc0 : s(c0, m) ∈ R) (hc1 : s(c1, m) ∈ R) (ha : s(a, ma) ∈ R) (hb : s(b, mb) ∈ R)
    (hc0N : ∀ u, s(c0, u) ∈ R → u = m ∨ u = a ∨ u = b ∨ u = oa ∨ u = ob)
    (hc1N : ∀ u, s(c1, u) ∈ R → u = m ∨ u = a ∨ u = b ∨ u = oa ∨ u = ob)
    (hoa : s(oa, c0) ∉ R ∧ s(oa, c1) ∉ R) (hob : s(ob, c0) ∉ R ∧ s(ob, c1) ∉ R)
    (h01 : c0 ≠ c1) (hab : a ≠ b) (hma : ma ≠ c0 ∧ ma ≠ c1) (hmb : mb ≠ c0 ∧ mb ≠ c1)
    (hm : m ≠ a ∧ m ≠ b) :
    (s(c0, a) ∈ R ∧ s(c1, b) ∈ R) ∨ (s(c0, b) ∈ R ∧ s(c1, a) ∈ R) := by
  obtain ⟨p, hpm, hp, _⟩ := D.other hc0
  obtain ⟨q, hqm, hq, _⟩ := D.other hc1
  have hp' : p = a ∨ p = b := by
    rcases hc0N p hp with h | h | h | h | h
    · exact absurd h hpm
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd (strF_comm.1 hp) hoa.1
    · subst h; exact absurd (strF_comm.1 hp) hob.1
  have hq' : q = a ∨ q = b := by
    rcases hc1N q hq with h | h | h | h | h
    · exact absurd h hqm
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd (strF_comm.1 hq) hoa.2
    · subst h; exact absurd (strF_comm.1 hq) hob.2
  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
  · exact (D.full ha (strF_comm.1 hp) hma.1 (strF_comm.1 hq) hma.2.symm h01.symm).elim
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hq⟩
  · exact (D.full hb (strF_comm.1 hp) hmb.1 (strF_comm.1 hq) hmb.2.symm h01.symm).elim

theorem StrFData.lower (D : StrFData n R) {e c d y b oy ob mc md my mb : Pt}
    (hev : IsVertex n e = true)
    (hc : s(c, mc) ∈ R) (hd : s(d, md) ∈ R) (hy : s(y, my) ∈ R) (hb : s(b, mb) ∈ R)
    (heN : ∀ u, s(e, u) ∈ R → u = c ∨ u = d ∨ u = y ∨ u = b ∨ u = oy ∨ u = ob)
    (hcN : ∀ u, s(c, u) ∈ R → u = mc ∨ u = e ∨ u = y ∨ u = b ∨ u = oy ∨ u = ob)
    (hdN : ∀ u, s(d, u) ∈ R → u = md ∨ u = e ∨ u = y ∨ u = b ∨ u = oy ∨ u = ob)
    (hyO : ∃ u, u ≠ my ∧ s(y, u) ∈ R ∧ (u = e ∨ u = c ∨ u = d ∨ u = b ∨ u = ob))
    (hbO : ∃ u, u ≠ mb ∧ s(b, u) ∈ R ∧ (u = e ∨ u = c ∨ u = d ∨ u = y ∨ u = oy))
    (hoy : s(oy, e) ∉ R ∧ s(oy, c) ∉ R ∧ s(oy, d) ∉ R ∧ s(oy, b) ∉ R)
    (hob : s(ob, e) ∉ R ∧ s(ob, c) ∉ R ∧ s(ob, d) ∉ R ∧ s(ob, y) ∉ R)
    (hec : e ≠ c) (hed : e ≠ d) (hey : e ≠ y) (heb : e ≠ b) (hcd : c ≠ d) (hcy : c ≠ y)
    (hcb : c ≠ b) (hdy : d ≠ y) (hdb : d ≠ b) (hyb : y ≠ b)
    (hmc : mc ≠ e ∧ mc ≠ d ∧ mc ≠ y ∧ mc ≠ b) (hmd : md ≠ e ∧ md ≠ c ∧ md ≠ y ∧ md ≠ b)
    (hmy : my ≠ e ∧ my ≠ c ∧ my ≠ d ∧ my ≠ b) (hmb : mb ≠ e ∧ mb ≠ c ∧ mb ≠ d ∧ mb ≠ y) :
    (s(e, d) ∈ R ∧ s(e, b) ∈ R ∧ s(c, y) ∈ R) ∨ (s(e, c) ∈ R ∧ s(e, b) ∈ R ∧ s(d, y) ∈ R) ∨
    (s(e, c) ∈ R ∧ s(e, d) ∈ R ∧ s(y, b) ∈ R) ∨ (s(e, c) ∈ R ∧ s(e, y) ∈ R ∧ s(d, b) ∈ R) ∨
    (s(e, d) ∈ R ∧ s(e, y) ∈ R ∧ s(c, b) ∈ R) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := D.two hev
  have hmem : ∀ u, s(e, u) ∈ R → u = c ∨ u = d ∨ u = y ∨ u = b := by
    intro u hu
    rcases heN u hu with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · subst h; exact absurd (strF_comm.1 hu) hoy.1
    · subst h; exact absurd (strF_comm.1 hu) hob.1
  -- partners of c, d (other than the middle)
  obtain ⟨pc, hpcm, hcpc, _⟩ := D.other hc
  obtain ⟨pd, hpdm, hdpd, _⟩ := D.other hd
  obtain ⟨py, hpym, hypy, hpy⟩ := hyO
  obtain ⟨pb, hpbm, hbpb, hpb⟩ := hbO
  have hpc : pc = e ∨ pc = y ∨ pc = b := by
    rcases hcN pc hcpc with h | h | h | h | h | h
    · exact absurd h hpcm
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · subst h; exact absurd (strF_comm.1 hcpc) hoy.2.1
    · subst h; exact absurd (strF_comm.1 hcpc) hob.2.1
  have hpd : pd = e ∨ pd = y ∨ pd = b := by
    rcases hdN pd hdpd with h | h | h | h | h | h
    · exact absurd h hpdm
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · subst h; exact absurd (strF_comm.1 hdpd) hoy.2.2.1
    · subst h; exact absurd (strF_comm.1 hdpd) hob.2.2.1
  have hpy' : py = e ∨ py = c ∨ py = d ∨ py = b := by
    rcases hpy with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · subst h; exact absurd (strF_comm.1 hypy) hob.2.2.2
  have hpb' : pb = e ∨ pb = c ∨ pb = d ∨ pb = y := by
    rcases hpb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · subst h; exact absurd (strF_comm.1 hbpb) hoy.2.2.2
  -- `e` is full with p q: any third neighbour of e is impossible
  have efull : ∀ w, s(e, w) ∈ R → w = p ∨ w = q := fun w hw => D.three hp hq hw hpq
  have hpair : (s(e, d) ∈ R ∧ s(e, b) ∈ R) ∨ (s(e, c) ∈ R ∧ s(e, b) ∈ R) ∨ (s(e, c) ∈ R ∧ s(e, d) ∈ R) ∨
      (s(e, c) ∈ R ∧ s(e, y) ∈ R) ∨ (s(e, d) ∈ R ∧ s(e, y) ∈ R) ∨ (s(e, y) ∈ R ∧ s(e, b) ∈ R) := by
    rcases hmem p hp with h | h | h | h <;> rcases hmem q hq with h' | h' | h' | h' <;>
      rw [h] at hp <;> rw [h'] at hq
    all_goals first
      | exact absurd (h.trans h'.symm) hpq
      | simp only [hp, hq, and_self, true_and, and_true, true_or, or_true]
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- state 0 : e ~ d, b ; c ~ y
    left; refine ⟨h1, h2, ?_⟩
    rcases hpc with rfl | rfl | rfl
    · rcases D.three h1 h2 (strF_comm.1 hcpc) hdb with h | h
      · exact absurd h hcd
      · exact absurd h hcb
    · exact hcpc
    · exact (D.full hb (strF_comm.1 h2) hmb.1 (strF_comm.1 hcpc) hmb.2.1.symm hec.symm).elim
  · -- state 1 : e ~ c, b ; d ~ y
    right; left; refine ⟨h1, h2, ?_⟩
    rcases hpd with rfl | rfl | rfl
    · rcases D.three h1 h2 (strF_comm.1 hdpd) hcb with h | h
      · exact absurd h hcd.symm
      · exact absurd h hdb
    · exact hdpd
    · exact (D.full hb (strF_comm.1 h2) hmb.1 (strF_comm.1 hdpd) hmb.2.2.1.symm hed.symm).elim
  · -- state 2 : e ~ c, d ; y ~ b
    right; right; left; refine ⟨h1, h2, ?_⟩
    rcases hpy' with rfl | rfl | rfl | rfl
    · rcases D.three h1 h2 (strF_comm.1 hypy) hcd with h | h
      · exact absurd h hcy.symm
      · exact absurd h hdy.symm
    · exact (D.full hc (strF_comm.1 h1) hmc.1 (strF_comm.1 hypy) hmc.2.2.1.symm hey.symm).elim
    · exact (D.full hd (strF_comm.1 h2) hmd.1 (strF_comm.1 hypy) hmd.2.2.1.symm hey.symm).elim
    · exact hypy
  · -- state 3 : e ~ c, y ; d ~ b
    right; right; right; left; refine ⟨h1, h2, ?_⟩
    rcases hpd with rfl | rfl | rfl
    · rcases D.three h1 h2 (strF_comm.1 hdpd) hcy with h | h
      · exact absurd h hcd.symm
      · exact absurd h hdy
    · exact (D.full hy (strF_comm.1 h2) hmy.1 (strF_comm.1 hdpd) hmy.2.2.1.symm hed.symm).elim
    · exact hdpd
  · -- state 4 : e ~ d, y ; c ~ b
    right; right; right; right; refine ⟨h1, h2, ?_⟩
    rcases hpc with rfl | rfl | rfl
    · rcases D.three h1 h2 (strF_comm.1 hcpc) hdy with h | h
      · exact absurd h hcd
      · exact absurd h hcy
    · exact (D.full hy (strF_comm.1 h2) hmy.1 (strF_comm.1 hcpc) hmy.2.1.symm hec.symm).elim
    · exact hcpc
  · -- impossible : e ~ y, b
    exfalso
    rcases hpc with rfl | rfl | rfl
    · rcases D.three h1 h2 (strF_comm.1 hcpc) hyb with h | h
      · exact hcy h
      · exact hcb h
    · exact D.full hy (strF_comm.1 h1) hmy.1 (strF_comm.1 hcpc) hmy.2.1.symm hec.symm
    · exact D.full hb (strF_comm.1 h2) hmb.1 (strF_comm.1 hcpc) hmb.2.1.symm hec.symm

end gadget

/-! ### Instantiation: states -/

section inst
variable {n : ℕ} {H : Finset (Sym2 (Vtx n))}

/-- The interface end of `A_j` not used by `F_j` (the one leading up). -/
def strFoA (s : Var → ℕ) (j : ℕ) : Pt := if s (.A j) = 0 then A' j else A j
/-- The interface end of `B_j` not used by `F_j`. -/
def strFoB (s : Var → ℕ) (j : ℕ) : Pt := if s (.B j) = 0 then B' j else B j

theorem strF_layer_le {n j : ℕ} : ∀ w ∈ layerVerts n j, w.2 ≤ j := by
  unfold layerVerts
  split_ifs <;> simp [ifaceA, ifaceB, ifaceX, ifaceY] <;> omega

theorem strF_linkA (D : StrFData n (raw H)) {j : ℕ} (hj : j < n) :
    statesOf n H (.A j) = 0 ↔ ¬ strFup (raw H) j (Kind.A, j) := by
  have t := D.term (i := j) (D.midA hj).1 (le_refl _)
  rw [← t.1]
  simp only [statesOf, hj, if_true, interfaceState]
  constructor
  · intro h
    split_ifs at h with hw
    obtain ⟨w, hw1, hw2⟩ := hw
    rw [Finset.mem_sdiff] at hw1
    refine ⟨w, strF_layer_le w hw1.1, ?_, hw2⟩
    rintro rfl; exact hw1.2 (by simp [ifaceA])
  · rintro ⟨w, hwj, hwm, hw⟩
    rw [if_pos]
    refine ⟨w, ?_, hw⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rcases strF_nb0_low (Or.inl rfl) (D.adj _ _ hw) hwj with rfl | rfl | rfl | rfl
      · exact absurd rfl hwm
      all_goals simp [layerVerts, ifaceA, ifaceB]
    · rcases strF_nbA_low hj1 (D.adj _ _ hw) hwj with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hwm
      all_goals simp [layerVerts, ifaceA, ifaceB, ifaceX, ifaceY, hj, show j ≠ 0 by omega,
        show j - 1 ≠ j by omega]

theorem strF_linkB (D : StrFData n (raw H)) {j : ℕ} (hj : j < n) :
    statesOf n H (.B j) = 0 ↔ ¬ strFup (raw H) j (Kind.B, j) := by
  have t := D.term (i := j) (D.midB hj).1 (le_refl _)
  rw [← t.1]
  simp only [statesOf, hj, if_true, interfaceState]
  constructor
  · intro h
    split_ifs at h with hw
    obtain ⟨w, hw1, hw2⟩ := hw
    rw [Finset.mem_sdiff] at hw1
    refine ⟨w, strF_layer_le w hw1.1, ?_, hw2⟩
    rintro rfl; exact hw1.2 (by simp [ifaceB])
  · rintro ⟨w, hwj, hwm, hw⟩
    rw [if_pos]
    refine ⟨w, ?_, hw⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rcases strF_nb0_low (Or.inr (Or.inr (Or.inl rfl))) (D.adj _ _ hw) hwj with rfl | rfl | rfl | rfl
      · simp [layerVerts, ifaceA, ifaceB]
      · exact absurd rfl hwm
      all_goals simp [layerVerts, ifaceA, ifaceB]
    · rcases strF_nbB_low hj1 (D.adj _ _ hw) hwj with rfl | rfl | rfl
      · exact absurd rfl hwm
      all_goals simp [layerVerts, ifaceA, ifaceB, ifaceX, ifaceY, hj, show j ≠ 0 by omega,
        show j - 1 ≠ j by omega]

theorem strF_termA (D : StrFData n (raw H)) {j : ℕ} (hj : j < n) :
    ((endA (statesOf n H) j = (Kind.A, j) ∧ strFoA (statesOf n H) j = (Kind.A1, j)) ∨
      (endA (statesOf n H) j = (Kind.A1, j) ∧ strFoA (statesOf n H) j = (Kind.A, j))) ∧
    s(endA (statesOf n H) j, (Kind.A2, j)) ∈ raw H ∧ s(strFoA (statesOf n H) j, (Kind.A2, j)) ∈ raw H ∧
    (∀ u, s(endA (statesOf n H) j, u) ∈ raw H → u.2 ≤ j) ∧
    (∀ u, s(strFoA (statesOf n H) j, u) ∈ raw H → u = (Kind.A2, j) ∨ j + 1 ≤ u.2) ∧
    strFup (raw H) j (strFoA (statesOf n H) j) ∧ strFdn (raw H) j (endA (statesOf n H) j) (Kind.A2, j) := by
  have hl := strF_linkA D hj
  have hc := (D.cutAB hj).1
  have tA := D.term (i := j) (D.midA hj).1 (le_refl _)
  have tA' := D.term (i := j) (D.midA hj).2 (le_refl _)
  have mA := D.midA hj
  by_cases h0 : statesOf n H (.A j) = 0
  · have hnu := hl.1 h0
    have hu' := hc.1 hnu
    have hdn := tA.1.2 hnu
    simp only [endA, strFoA, h0, if_true]
    exact ⟨Or.inl (by simp), mA.1, mA.2, tA.2.1 hdn, tA'.2.2 hu', hu', hdn⟩
  · have hu : strFup (raw H) j (Kind.A, j) := by
      by_contra h; exact h0 (hl.2 h)
    have hnu' : ¬ strFup (raw H) j (Kind.A1, j) := fun h => (hc.2 h) hu
    have hdn := tA'.1.2 hnu'
    simp only [endA, strFoA, h0, if_false]
    exact ⟨Or.inr (by simp), mA.2, mA.1, tA'.2.1 hdn, tA.2.2 hu, hu, hdn⟩

theorem strF_termB (D : StrFData n (raw H)) {j : ℕ} (hj : j < n) :
    ((endB (statesOf n H) j = (Kind.B, j) ∧ strFoB (statesOf n H) j = (Kind.B1, j)) ∨
      (endB (statesOf n H) j = (Kind.B1, j) ∧ strFoB (statesOf n H) j = (Kind.B, j))) ∧
    s(endB (statesOf n H) j, (Kind.B2, j)) ∈ raw H ∧ s(strFoB (statesOf n H) j, (Kind.B2, j)) ∈ raw H ∧
    (∀ u, s(endB (statesOf n H) j, u) ∈ raw H → u.2 ≤ j) ∧
    (∀ u, s(strFoB (statesOf n H) j, u) ∈ raw H → u = (Kind.B2, j) ∨ j + 1 ≤ u.2) ∧
    strFup (raw H) j (strFoB (statesOf n H) j) ∧ strFdn (raw H) j (endB (statesOf n H) j) (Kind.B2, j) := by
  have hl := strF_linkB D hj
  have hc := (D.cutAB hj).2
  have tA := D.term (i := j) (D.midB hj).1 (le_refl _)
  have tA' := D.term (i := j) (D.midB hj).2 (le_refl _)
  have mA := D.midB hj
  by_cases h0 : statesOf n H (.B j) = 0
  · have hnu := hl.1 h0
    have hu' := hc.1 hnu
    have hdn := tA.1.2 hnu
    simp only [endB, strFoB, h0, if_true]
    exact ⟨Or.inl (by simp), mA.1, mA.2, tA.2.1 hdn, tA'.2.2 hu', hu', hdn⟩
  · have hu : strFup (raw H) j (Kind.B, j) := by
      by_contra h; exact h0 (hl.2 h)
    have hnu' : ¬ strFup (raw H) j (Kind.B1, j) := fun h => (hc.2 h) hu
    have hdn := tA'.1.2 hnu'
    simp only [endB, strFoB, h0, if_false]
    exact ⟨Or.inr (by simp), mA.2, mA.1, tA'.2.1 hdn, tA.2.2 hu, hu, hdn⟩

theorem strF_endX (s : Var → ℕ) (i : ℕ) : endX s i = strFoA s (i - 1) := rfl
theorem strF_endY (s : Var → ℕ) (i : ℕ) : endY s i = strFoB s (i - 1) := rfl

end inst

/-! ### Generic gadget instantiations -/

section ginst
variable {n : ℕ} {R : Finset (Sym2 Pt)}

theorem StrFData.upperG (hR : StrFData n R) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) {a oa x ox : Pt}
    (hA : (a = (Kind.A, i) ∧ oa = (Kind.A1, i)) ∨ (a = (Kind.A1, i) ∧ oa = (Kind.A, i)))
    (hX : (ox = (Kind.A, i - 1) ∧ x = (Kind.A1, i - 1)) ∨ (ox = (Kind.A1, i - 1) ∧ x = (Kind.A, i - 1)))
    (haM : s(a, (Kind.A2, i)) ∈ R) (hxM : s(x, (Kind.A2, i - 1)) ∈ R)
    (hoaup : ∀ u, s(oa, u) ∈ R → u = (Kind.A2, i) ∨ i + 1 ≤ u.2)
    (hoxdn : ∀ u, s(ox, u) ∈ R → u.2 ≤ i - 1)
    (hxU : strFup R (i - 1) x) :
    (s(D i, C' i) ∈ R ∧ s(x, a) ∈ R) ∨
    (s(D i, C' i) ∉ R ∧ s(D i, a) ∈ R ∧ s(C' i, x) ∈ R) ∨
    (s(D i, C' i) ∉ R ∧ s(D i, A i) ∉ R ∧ s(D i, A' i) ∉ R ∧ s(D i, x) ∈ R ∧ s(C' i, a) ∈ R) := by
  have hne : i - 1 ≠ i := by omega
  have hi' : i - 1 + 1 = i := by omega
  have dm := strF_comm.1 (hR.midD hi1 hi).1
  obtain ⟨w, hw, hxw⟩ := hxU
  have g := hR.upper (d := (Kind.D, i)) (c := (Kind.C1, i)) (md := (Kind.D2, i)) (mc := (Kind.C2, i))
      (ma := (Kind.A2, i)) (mx := (Kind.A2, i - 1)) (a := a) (oa := oa) (x := x) (ox := ox)
      dm (strF_comm.1 (hR.midC hi).2) haM hxM
      (by intro u hu; rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbD hi1 (hR.adj _ _ hu) with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hne])
      (by intro u hu; rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbC1 hi1 (hR.adj _ _ hu) with rfl|rfl|rfl|rfl|rfl <;> simp [hne])
      (by
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbA_high (by simp) (hR.adj _ _ hxw) hw with ⟨_, rfl|rfl|rfl|rfl⟩ | ⟨h, _⟩
        all_goals first
          | omega
          | exact ⟨_, by simp [hi'], hxw, by simp [hi']⟩)
      (by
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rcases hoaup _ h with h | h <;>
          (try simp at h) <;> omega)
      (by
        rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := hoxdn _ h <;>
          (try simp at this) <;> omega)
      (by simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega)
      (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega)
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rcases g with g | g | g
    · exact Or.inl g
    · refine Or.inr (Or.inl ⟨fun h => hR.full dm g.1 (by simp) h (by simp) (by simp), g.1, g.2⟩)
    · refine Or.inr (Or.inr ⟨fun h => hR.full dm g.1 (by simp) h (by simp) (by simp),
        fun h => hR.full dm g.1 (by simp) h (by simp) (by simp <;> omega),
        fun h => hR.full dm g.1 (by simp) h (by simp) (by simp <;> omega), g.1, g.2⟩)

theorem StrFData.lowerG (hR : StrFData n R) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) {b ob y oy : Pt}
    (hB : (b = (Kind.B, i) ∧ ob = (Kind.B1, i)) ∨ (b = (Kind.B1, i) ∧ ob = (Kind.B, i)))
    (hY : (oy = (Kind.B, i - 1) ∧ y = (Kind.B1, i - 1)) ∨ (oy = (Kind.B1, i - 1) ∧ y = (Kind.B, i - 1)))
    (hbM : s(b, (Kind.B2, i)) ∈ R) (hyM : s(y, (Kind.B2, i - 1)) ∈ R)
    (hobup : ∀ u, s(ob, u) ∈ R → u = (Kind.B2, i) ∨ i + 1 ≤ u.2)
    (hoydn : ∀ u, s(oy, u) ∈ R → u.2 ≤ i - 1)
    (hyU : strFup R (i - 1) y) (hbdn : strFdn R i b (Kind.B2, i)) :
    (s(E i, D' i) ∈ R ∧ s(E i, b) ∈ R ∧ s(C i, y) ∈ R) ∨
    (s(E i, D' i) ∉ R ∧ s(E i, C i) ∈ R ∧ s(E i, b) ∈ R ∧ s(D' i, y) ∈ R) ∨
    (s(E i, B i) ∉ R ∧ s(E i, B' i) ∉ R ∧ s(E i, C i) ∈ R ∧ s(E i, D' i) ∈ R ∧ s(y, b) ∈ R) ∨
    (s(E i, D' i) ∉ R ∧ s(E i, B i) ∉ R ∧ s(E i, B' i) ∉ R ∧ s(E i, C i) ∈ R ∧ s(E i, y) ∈ R ∧
      s(D' i, b) ∈ R) ∨
    (s(E i, C i) ∉ R ∧ s(E i, B i) ∉ R ∧ s(E i, B' i) ∉ R ∧ s(E i, D' i) ∈ R ∧ s(E i, y) ∈ R ∧
      s(C i, b) ∈ R) := by
  have hne : i - 1 ≠ i := by omega
  have hi' : i - 1 + 1 = i := by omega
  obtain ⟨w, hw, hyw⟩ := hyU
  obtain ⟨w', hw', hw'm, hbw⟩ := hbdn
  have g := hR.lower (e := (Kind.E, i)) (c := (Kind.C, i)) (d := (Kind.D1, i)) (mc := (Kind.C2, i))
      (md := (Kind.D2, i)) (my := (Kind.B2, i - 1)) (mb := (Kind.B2, i)) (b := b) (ob := ob) (y := y) (oy := oy)
      (by simp [IsVertex, hi1, hi]) (strF_comm.1 (hR.midC hi).1) (strF_comm.1 (hR.midD hi1 hi).2) hyM hbM
      (by intro u hu; rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbE hi1 (hR.adj _ _ hu) with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hne])
      (by intro u hu; rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbC hi1 hi (hR.adj _ _ hu) with rfl|rfl|rfl|rfl|rfl <;> simp [hne])
      (by intro u hu; rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbD1 hi1 (hR.adj _ _ hu) with rfl|rfl|rfl|rfl|rfl <;> simp [hne])
      (by
        rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbB_high (by simp) (hR.adj _ _ hyw) hw with ⟨_, rfl|rfl|rfl|rfl|rfl⟩ | ⟨h, _⟩
        all_goals first
          | omega
          | exact ⟨_, by simp [hi'], hyw, by simp [hi']⟩)
      (by
        have hbl : w' = (Kind.B2, i) ∨ w' = (Kind.E, i) ∨ w' = (Kind.C, i) ∨ w' = (Kind.D1, i) ∨
            w' = (Kind.B, i - 1) ∨ w' = (Kind.B1, i - 1) := by
          rcases hB with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · rcases strF_nbB_low hi1 (hR.adj _ _ hbw) hw' with h | h | h <;> simp [h]
          · rcases strF_nbB1_low hi1 (hR.adj _ _ hbw) hw' with h | h | h | h | h | h <;> simp [h]
        rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbl with rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first
          | exact absurd rfl hw'm
          | exact ⟨_, hw'm, hbw, by simp [hne]⟩)
      (by
        rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := hoydn _ h <;>
          (try simp at this) <;> omega)
      (by
        rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rcases hobup _ h with h | h <;>
          (try simp at h) <;> omega)
      (by simp) (by simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega)
      (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega) (by rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega)
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rcases g with g | g | g | g | g
    · exact Or.inl g
    · exact Or.inr (Or.inl ⟨fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp), g⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp),
        fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp), g⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp),
        fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp <;> omega),
        fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp <;> omega), g⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp),
        fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp <;> omega),
        fun h => hR.full g.1 g.2.1 (by simp) h (by simp) (by simp <;> omega), g⟩)))

theorem StrFData.f0G (hR : StrFData n R) (hn : 1 ≤ n) {a oa b ob : Pt}
    (hA : (a = (Kind.A, 0) ∧ oa = (Kind.A1, 0)) ∨ (a = (Kind.A1, 0) ∧ oa = (Kind.A, 0)))
    (hB : (b = (Kind.B, 0) ∧ ob = (Kind.B1, 0)) ∨ (b = (Kind.B1, 0) ∧ ob = (Kind.B, 0)))
    (haM : s(a, (Kind.A2, 0)) ∈ R) (hbM : s(b, (Kind.B2, 0)) ∈ R)
    (hoaup : ∀ u, s(oa, u) ∈ R → u = (Kind.A2, 0) ∨ 0 + 1 ≤ u.2)
    (hobup : ∀ u, s(ob, u) ∈ R → u = (Kind.B2, 0) ∨ 0 + 1 ≤ u.2) :
    (s(C 0, a) ∈ R ∧ s(C' 0, b) ∈ R) ∨
    (s(C 0, A 0) ∉ R ∧ s(C 0, A' 0) ∉ R ∧ s(C 0, b) ∈ R ∧ s(C' 0, a) ∈ R) := by
  have h0 : 0 < n := by omega
  have g := hR.f0 (c0 := (Kind.C, 0)) (c1 := (Kind.C1, 0)) (m := (Kind.C2, 0)) (ma := (Kind.A2, 0))
    (mb := (Kind.B2, 0)) (a := a) (b := b) (oa := oa) (ob := ob)
    (strF_comm.1 (hR.midC h0).1) (strF_comm.1 (hR.midC h0).2) haM hbM
    (by intro u hu; rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbC0 hn (Or.inl rfl) (hR.adj _ _ hu) with rfl|rfl|rfl|rfl|rfl <;> simp)
    (by intro u hu; rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strF_nbC0 hn (Or.inr rfl) (hR.adj _ _ hu) with rfl|rfl|rfl|rfl|rfl <;> simp)
    (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases hoaup _ h with h | h <;> (try simp at h) <;> omega)
    (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases hobup _ h with h | h <;> (try simp at h) <;> omega)
    (by simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rcases g with g | g
    · exact Or.inl g
    · exact Or.inr ⟨fun h => hR.full (strF_comm.1 (hR.midC h0).1) g.1 (by simp) h (by simp) (by simp),
        fun h => hR.full (strF_comm.1 (hR.midC h0).1) g.1 (by simp) h (by simp) (by simp), g⟩

theorem StrFData.fnG (hR : StrFData n R) (hn : 1 ≤ n) {x : Pt}
    (hx : x = (Kind.A, n - 1) ∨ x = (Kind.A1, n - 1) ∨ x = (Kind.B, n - 1) ∨ x = (Kind.B1, n - 1))
    (hxU : strFup R (n - 1) x) : s(C n, x) ∈ R := by
  obtain ⟨w, hw, hxw⟩ := hxU
  have hn' : n - 1 + 1 = n := by omega
  rcases hx with rfl | rfl | rfl | rfl
  · rcases strF_nbA_high (Or.inl rfl) (hR.adj _ _ hxw) hw with ⟨h, -⟩ | ⟨-, rfl⟩
    · omega
    · exact strF_comm.1 hxw
  · rcases strF_nbA_high (Or.inr rfl) (hR.adj _ _ hxw) hw with ⟨h, -⟩ | ⟨-, rfl⟩
    · omega
    · exact strF_comm.1 hxw
  · rcases strF_nbB_high (Or.inl rfl) (hR.adj _ _ hxw) hw with ⟨h, -⟩ | ⟨-, rfl⟩
    · omega
    · exact strF_comm.1 hxw
  · rcases strF_nbB_high (Or.inr rfl) (hR.adj _ _ hxw) hw with ⟨h, -⟩ | ⟨-, rfl⟩
    · omega
    · exact strF_comm.1 hxw

theorem StrFData.loClosed (hR : StrFData n R) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) {x ox y oy : Pt}
    (hX : (ox = (Kind.A, i - 1) ∧ x = (Kind.A1, i - 1)) ∨ (ox = (Kind.A1, i - 1) ∧ x = (Kind.A, i - 1)))
    (hY : (oy = (Kind.B, i - 1) ∧ y = (Kind.B1, i - 1)) ∨ (oy = (Kind.B1, i - 1) ∧ y = (Kind.B, i - 1)))
    (hoxdn : ∀ u, s(ox, u) ∈ R → u.2 ≤ i - 1) (hoydn : ∀ u, s(oy, u) ∈ R → u.2 ≤ i - 1)
    (T : Finset Pt) (hT : ∀ t ∈ T, IsVertex n t = true ∧ t.2 = i) (hTne : T.Nonempty)
    (hTcl : ∀ t ∈ T, ∀ u, s(t, u) ∈ R → u.2 ≤ i - 1 ∨ u ∈ T)
    (hxT : ∀ u, s(x, u) ∈ R → i ≤ u.2 → u ∈ T) (hyT : ∀ u, s(y, u) ∈ R → i ≤ u.2 → u ∈ T) : False := by
  classical
  let S : Finset Pt := (vertices n).filter (fun p => p.2 ≤ i - 1) ∪ T
  have memS : ∀ p, p ∈ S ↔ (IsVertex n p = true ∧ p.2 ≤ i - 1) ∨ p ∈ T := by
    intro p; simp [S, mem_vertices_iff]
  apply hR.closed S (fun p hp => by
      rcases (memS p).1 hp with h | h
      · exact h.1
      · exact (hT p h).1)
    (by obtain ⟨t, ht⟩ := hTne; exact ⟨t, (memS t).2 (Or.inr ht)⟩)
    ⟨(Kind.C, n), by simp [IsVertex], fun h => by
      rcases (memS _).1 h with h | h
      · have := h.2; simp at this; omega
      · have := (hT _ h).2; simp at this; omega⟩
  intro z hz u hzu
  have hu := hR.vr hzu
  rw [memS] at hz ⊢
  rcases hz with ⟨hzv, hzi⟩ | hzT
  · by_cases hui : u.2 ≤ i - 1
    · exact Or.inl ⟨hu, hui⟩
    · right
      have hc := (strF_cross (hR.adj _ _ hzu) hzi (show i - 1 + 1 ≤ u.2 by omega)).1
      have hzz : z = x ∨ z = y ∨ z = ox ∨ z = oy := by
        rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hc with rfl | rfl | rfl | rfl <;> simp
      rcases hzz with rfl | rfl | rfl | rfl
      · exact hxT u hzu (by omega)
      · exact hyT u hzu (by omega)
      · exact absurd (hoxdn u hzu) hui
      · exact absurd (hoydn u hzu) hui
  · rcases hTcl z hzT u hzu with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr h

/-- forbidden `(D_i, E_i) = (0, 2)`: a closed 7-cycle. -/
theorem StrFData.forb02 (hR : StrFData n R) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n)
    (h1 : s(D i, C' i) ∈ R) (h2 : s(E i, C i) ∈ R) (h3 : s(E i, D' i) ∈ R) : False := by
  have mc := hR.midC hi
  have md := hR.midD hi1 hi
  let T : Finset Pt := {C' i, C'' i, C i, E i, D' i, D'' i, D i}
  apply hR.closed T (fun p hp => by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsVertex, hi1, hi]; omega)
    ⟨C i, by simp [T]⟩ ⟨(Kind.C, n), by simp [IsVertex], by simp [T]; omega⟩
  intro t ht u hu
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hR.three (strF_comm.1 mc.2) (strF_comm.1 h1) hu (by simp) with rfl | rfl <;> simp [T]
  · rcases hR.three mc.1 mc.2 hu (by simp) with rfl | rfl <;> simp [T]
  · rcases hR.three (strF_comm.1 mc.1) (strF_comm.1 h2) hu (by simp) with rfl | rfl <;> simp [T]
  · rcases hR.three h2 h3 hu (by simp) with rfl | rfl <;> simp [T]
  · rcases hR.three (strF_comm.1 md.2) (strF_comm.1 h3) hu (by simp) with rfl | rfl <;> simp [T]
  · rcases hR.three md.1 md.2 hu (by simp) with rfl | rfl <;> simp [T]
  · rcases hR.three (strF_comm.1 md.1) h1 hu (by simp) with rfl | rfl <;> simp [T]

section forb
variable {i : ℕ} {x ox y oy : Pt}

theorem StrFData.forb10 (hR : StrFData n R) (hi1 : 1 ≤ i) (hi : i < n)
    (hX : (ox = (Kind.A, i - 1) ∧ x = (Kind.A1, i - 1)) ∨ (ox = (Kind.A1, i - 1) ∧ x = (Kind.A, i - 1)))
    (hY : (oy = (Kind.B, i - 1) ∧ y = (Kind.B1, i - 1)) ∨ (oy = (Kind.B1, i - 1) ∧ y = (Kind.B, i - 1)))
    (hoxdn : ∀ u, s(ox, u) ∈ R → u.2 ≤ i - 1) (hoydn : ∀ u, s(oy, u) ∈ R → u.2 ≤ i - 1)
    (hxM : s(x, (Kind.A2, i - 1)) ∈ R) (hyM : s(y, (Kind.B2, i - 1)) ∈ R)
    (h1 : s(C' i, x) ∈ R) (h2 : s(C i, y) ∈ R) : False := by
  have mc := hR.midC hi
  have hx2 : x.2 = i - 1 := by rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hy2 : y.2 = i - 1 := by rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hxk : x ≠ (Kind.C2, i) ∧ y ≠ (Kind.C2, i) := by
    rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  apply hR.loClosed hi1 hi hX hY hoxdn hoydn {C' i, C'' i, C i}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simp [IsVertex, hi]; omega)
    ⟨C i, by simp⟩
  · intro t ht u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rcases hR.three (strF_comm.1 mc.2) h1 hu (Ne.symm hxk.1) with rfl | rfl <;> simp [hx2]
    · rcases hR.three mc.1 mc.2 hu (by simp) with rfl | rfl <;> simp
    · rcases hR.three (strF_comm.1 mc.1) h2 hu (Ne.symm hxk.2) with rfl | rfl <;> simp [hy2]
  · intro u hu hui
    rcases hR.three hxM (strF_comm.1 h1) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp
  · intro u hu hui
    rcases hR.three hyM (strF_comm.1 h2) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp

theorem StrFData.forb13 (hR : StrFData n R) (hi1 : 1 ≤ i) (hi : i < n)
    (hX : (ox = (Kind.A, i - 1) ∧ x = (Kind.A1, i - 1)) ∨ (ox = (Kind.A1, i - 1) ∧ x = (Kind.A, i - 1)))
    (hY : (oy = (Kind.B, i - 1) ∧ y = (Kind.B1, i - 1)) ∨ (oy = (Kind.B1, i - 1) ∧ y = (Kind.B, i - 1)))
    (hoxdn : ∀ u, s(ox, u) ∈ R → u.2 ≤ i - 1) (hoydn : ∀ u, s(oy, u) ∈ R → u.2 ≤ i - 1)
    (hxM : s(x, (Kind.A2, i - 1)) ∈ R) (hyM : s(y, (Kind.B2, i - 1)) ∈ R)
    (h1 : s(C' i, x) ∈ R) (h2 : s(E i, C i) ∈ R) (h3 : s(E i, y) ∈ R) : False := by
  have mc := hR.midC hi
  have hx2 : x.2 = i - 1 := by rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hy2 : y.2 = i - 1 := by rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hxk : x ≠ (Kind.C2, i) ∧ y ≠ (Kind.C, i) := by
    rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  apply hR.loClosed hi1 hi hX hY hoxdn hoydn {C' i, C'' i, C i, E i}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp [IsVertex, hi, hi1]; omega)
    ⟨C i, by simp⟩
  · intro t ht u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rcases hR.three (strF_comm.1 mc.2) h1 hu (Ne.symm hxk.1) with rfl | rfl <;> simp [hx2]
    · rcases hR.three mc.1 mc.2 hu (by simp) with rfl | rfl <;> simp
    · rcases hR.three (strF_comm.1 mc.1) (strF_comm.1 h2) hu (by simp) with rfl | rfl <;> simp
    · rcases hR.three h2 h3 hu (Ne.symm hxk.2) with rfl | rfl <;> simp [hy2]
  · intro u hu hui
    rcases hR.three hxM (strF_comm.1 h1) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp
  · intro u hu hui
    rcases hR.three hyM (strF_comm.1 h3) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp

theorem StrFData.forb21 (hR : StrFData n R) (hi1 : 1 ≤ i) (hi : i < n)
    (hX : (ox = (Kind.A, i - 1) ∧ x = (Kind.A1, i - 1)) ∨ (ox = (Kind.A1, i - 1) ∧ x = (Kind.A, i - 1)))
    (hY : (oy = (Kind.B, i - 1) ∧ y = (Kind.B1, i - 1)) ∨ (oy = (Kind.B1, i - 1) ∧ y = (Kind.B, i - 1)))
    (hoxdn : ∀ u, s(ox, u) ∈ R → u.2 ≤ i - 1) (hoydn : ∀ u, s(oy, u) ∈ R → u.2 ≤ i - 1)
    (hxM : s(x, (Kind.A2, i - 1)) ∈ R) (hyM : s(y, (Kind.B2, i - 1)) ∈ R)
    (h1 : s(D i, x) ∈ R) (h2 : s(D' i, y) ∈ R) : False := by
  have md := hR.midD hi1 hi
  have hx2 : x.2 = i - 1 := by rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hy2 : y.2 = i - 1 := by rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hxk : x ≠ (Kind.D2, i) ∧ y ≠ (Kind.D2, i) := by
    rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  apply hR.loClosed hi1 hi hX hY hoxdn hoydn {D i, D'' i, D' i}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simp [IsVertex, hi, hi1])
    ⟨D i, by simp⟩
  · intro t ht u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rcases hR.three (strF_comm.1 md.1) h1 hu (Ne.symm hxk.1) with rfl | rfl <;> simp [hx2]
    · rcases hR.three md.1 md.2 hu (by simp) with rfl | rfl <;> simp
    · rcases hR.three (strF_comm.1 md.2) h2 hu (Ne.symm hxk.2) with rfl | rfl <;> simp [hy2]
  · intro u hu hui
    rcases hR.three hxM (strF_comm.1 h1) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp
  · intro u hu hui
    rcases hR.three hyM (strF_comm.1 h2) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp

theorem StrFData.forb24 (hR : StrFData n R) (hi1 : 1 ≤ i) (hi : i < n)
    (hX : (ox = (Kind.A, i - 1) ∧ x = (Kind.A1, i - 1)) ∨ (ox = (Kind.A1, i - 1) ∧ x = (Kind.A, i - 1)))
    (hY : (oy = (Kind.B, i - 1) ∧ y = (Kind.B1, i - 1)) ∨ (oy = (Kind.B1, i - 1) ∧ y = (Kind.B, i - 1)))
    (hoxdn : ∀ u, s(ox, u) ∈ R → u.2 ≤ i - 1) (hoydn : ∀ u, s(oy, u) ∈ R → u.2 ≤ i - 1)
    (hxM : s(x, (Kind.A2, i - 1)) ∈ R) (hyM : s(y, (Kind.B2, i - 1)) ∈ R)
    (h1 : s(D i, x) ∈ R) (h2 : s(E i, D' i) ∈ R) (h3 : s(E i, y) ∈ R) : False := by
  have md := hR.midD hi1 hi
  have hx2 : x.2 = i - 1 := by rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hy2 : y.2 = i - 1 := by rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hxk : x ≠ (Kind.D2, i) ∧ y ≠ (Kind.D1, i) := by
    rcases hX with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  apply hR.loClosed hi1 hi hX hY hoxdn hoydn {D i, D'' i, D' i, E i}
    (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp [IsVertex, hi, hi1])
    ⟨D i, by simp⟩
  · intro t ht u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rcases hR.three (strF_comm.1 md.1) h1 hu (Ne.symm hxk.1) with rfl | rfl <;> simp [hx2]
    · rcases hR.three md.1 md.2 hu (by simp) with rfl | rfl <;> simp
    · rcases hR.three (strF_comm.1 md.2) (strF_comm.1 h2) hu (by simp) with rfl | rfl <;> simp
    · rcases hR.three h2 h3 hu (Ne.symm hxk.2) with rfl | rfl <;> simp [hy2]
  · intro u hu hui
    rcases hR.three hxM (strF_comm.1 h1) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp
  · intro u hu hui
    rcases hR.three hyM (strF_comm.1 h3) hu (by simp) with rfl | rfl
    · simp at hui; omega
    · simp

end forb

end ginst

/-! ### Assembly -/

section final
variable {n : ℕ} {H : Finset (Sym2 (Vtx n))}

theorem strF_layer (hR : StrFData n (raw H)) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) :
    (∀ e ∈ pairsUpper (statesOf n H) i, e ∈ raw H) ∧ (∀ e ∈ pairsLower (statesOf n H) i, e ∈ raw H) ∧
    ((statesOf n H (.D i), statesOf n H (.E i)) ∉ ([(0, 2), (1, 0), (1, 3), (2, 1), (2, 4)] : List (ℕ × ℕ))) ∧
    (statesOf n H (.D i) = 2 → statesOf n H (.A i) = 0) ∧
    (statesOf n H (.E i) = 2 → (statesOf n H (.B (i - 1)), statesOf n H (.B i)) ≠ (1, 0)) ∧
    (statesOf n H (.E i) = 3 ∨ statesOf n H (.E i) = 4 → statesOf n H (.B i) = 1) := by
  have tA := strF_termA hR hi
  have tX := strF_termA hR (show i - 1 < n by omega)
  have tB := strF_termB hR hi
  have tY := strF_termB hR (show i - 1 < n by omega)
  have U := hR.upperG hi1 hi tA.1 tX.1 tA.2.1 tX.2.2.1 tA.2.2.2.2.1 tX.2.2.2.1 tX.2.2.2.2.2.1
  have L := hR.lowerG hi1 hi tB.1 tY.1 tB.2.1 tY.2.2.1 tB.2.2.2.2.1 tY.2.2.2.1 tY.2.2.2.2.2.1
    tB.2.2.2.2.2.2
  have U' : (statesOf n H (.D i) = 0 ∧ s(D i, C' i) ∈ raw H ∧
        s(strFoA (statesOf n H) (i - 1), endA (statesOf n H) i) ∈ raw H) ∨
      (statesOf n H (.D i) = 1 ∧ s(D i, endA (statesOf n H) i) ∈ raw H ∧
        s(C' i, strFoA (statesOf n H) (i - 1)) ∈ raw H) ∨
      (statesOf n H (.D i) = 2 ∧ s(D i, strFoA (statesOf n H) (i - 1)) ∈ raw H ∧
        s(C' i, endA (statesOf n H) i) ∈ raw H) := by
    rcases U with U | U | U
    · exact Or.inl ⟨by simp [statesOf, hi1, hi, U.1], U⟩
    · have hDA : s(D i, A i) ∈ raw H ∨ s(D i, A' i) ∈ raw H := by
        rcases tA.1 with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h] at U; exact Or.inl U.2.1
        · rw [h] at U; exact Or.inr U.2.1
      exact Or.inr (Or.inl ⟨by simp [statesOf, hi1, hi, U.1, hDA], U.2⟩)
    · exact Or.inr (Or.inr ⟨by simp [statesOf, hi1, hi, U.1, U.2.1, U.2.2.1], U.2.2.2⟩)
  have hEB : s(E i, endB (statesOf n H) i) ∈ raw H → (s(E i, B i) ∈ raw H ∨ s(E i, B' i) ∈ raw H) := by
    intro h
    rcases tB.1 with ⟨hb, -⟩ | ⟨hb, -⟩
    · rw [hb] at h; exact Or.inl h
    · rw [hb] at h; exact Or.inr h
  have L' : (statesOf n H (.E i) = 0 ∧ s(E i, D' i) ∈ raw H ∧ s(E i, endB (statesOf n H) i) ∈ raw H ∧
        s(C i, strFoB (statesOf n H) (i - 1)) ∈ raw H) ∨
      (statesOf n H (.E i) = 1 ∧ s(E i, C i) ∈ raw H ∧ s(E i, endB (statesOf n H) i) ∈ raw H ∧
        s(D' i, strFoB (statesOf n H) (i - 1)) ∈ raw H) ∨
      (statesOf n H (.E i) = 2 ∧ s(E i, C i) ∈ raw H ∧ s(E i, D' i) ∈ raw H ∧
        s(strFoB (statesOf n H) (i - 1), endB (statesOf n H) i) ∈ raw H) ∨
      (statesOf n H (.E i) = 3 ∧ s(E i, C i) ∈ raw H ∧ s(E i, strFoB (statesOf n H) (i - 1)) ∈ raw H ∧
        s(D' i, endB (statesOf n H) i) ∈ raw H) ∨
      (statesOf n H (.E i) = 4 ∧ s(E i, D' i) ∈ raw H ∧ s(E i, strFoB (statesOf n H) (i - 1)) ∈ raw H ∧
        s(C i, endB (statesOf n H) i) ∈ raw H) := by
    rcases L with L | L | L | L | L
    · exact Or.inl ⟨by simp [statesOf, hi1, hi, L.1, hEB L.2.1], L⟩
    · exact Or.inr (Or.inl ⟨by simp [statesOf, hi1, hi, L.1, L.2.1, hEB L.2.2.1], L.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp [statesOf, hi1, hi, L.1, L.2.1, L.2.2.1, L.2.2.2.1], L.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp [statesOf, hi1, hi, L.1, L.2.1, L.2.2.1, L.2.2.2.1], L.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simp [statesOf, hi1, hi, L.1, L.2.1, L.2.2.1, L.2.2.2.1], L.2.2.2⟩)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases U' with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> intro e he <;>
      simp only [pairsUpper, h, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl
    all_goals first | exact h1 | exact h2
  · rcases L' with ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ |
      ⟨h, h1, h2, h3⟩ <;> intro e he <;>
      simp only [pairsLower, h, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl
    all_goals first | exact h1 | exact h2 | exact h3
  · rcases U' with ⟨hd, U⟩ | ⟨hd, U⟩ | ⟨hd, U⟩ <;>
      rcases L' with ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ <;> rw [hd, he]
    all_goals first
      | decide
      | exact (hR.forb02 hi1 hi U.1 L.1 L.2.1).elim
      | exact (hR.forb10 hi1 hi tX.1 tY.1 tX.2.2.2.1 tY.2.2.2.1 tX.2.2.1 tY.2.2.1 U.2 L.2.2).elim
      | exact (hR.forb13 hi1 hi tX.1 tY.1 tX.2.2.2.1 tY.2.2.2.1 tX.2.2.1 tY.2.2.1 U.2 L.1 L.2.1).elim
      | exact (hR.forb21 hi1 hi tX.1 tY.1 tX.2.2.2.1 tY.2.2.2.1 tX.2.2.1 tY.2.2.1 U.1 L.2.2).elim
      | exact (hR.forb24 hi1 hi tX.1 tY.1 tX.2.2.2.1 tY.2.2.2.1 tX.2.2.1 tY.2.2.1 U.1 L.1 L.2.1).elim
  · intro h2
    by_contra hA0
    have ha : endA (statesOf n H) i = A' i := by simp [endA, hA0]
    rcases U' with ⟨hd, U⟩ | ⟨hd, U⟩ | ⟨hd, U⟩
    · omega
    · omega
    · rw [ha] at U
      rcases strF_nbC1 hi1 (hR.adj _ _ U.2) with h | h | h | h | h <;> simp at h <;> omega
  · intro h2 heq
    simp only [Prod.mk.injEq] at heq
    have hy : strFoB (statesOf n H) (i - 1) = B (i - 1) := by simp [strFoB, heq.1]
    have hb : endB (statesOf n H) i = B i := by simp [endB, heq.2]
    rcases L' with ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ <;> (try omega)
    rw [hy, hb] at L
    rcases strF_nbB_low hi1 (hR.adj _ _ (strF_comm.1 L.2.2)) (Nat.sub_le i 1) with h | h | h <;>
      simp at h
  · intro h34
    have hB01 : statesOf n H (.B i) = 0 ∨ statesOf n H (.B i) = 1 := by
      simp only [statesOf, hi, if_true, interfaceState]; split_ifs <;> simp
    rcases hB01 with h0 | h1
    · exfalso
      have hb : endB (statesOf n H) i = B i := by simp [endB, h0]
      rcases L' with ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ | ⟨he, L⟩ <;> (try omega)
      · rw [hb] at L
        rcases strF_nbD1 hi1 (hR.adj _ _ L.2.2) with h | h | h | h | h <;> simp at h <;> omega
      · rw [hb] at L
        rcases strF_nbC hi1 hi (hR.adj _ _ L.2.2) with h | h | h | h | h <;> simp at h <;> omega
    · exact h1

theorem strF_f0 (hR : StrFData n (raw H)) (hn : 1 ≤ n) : ∀ e ∈ pairsF0 (statesOf n H), e ∈ raw H := by
  have h0 : 0 < n := by omega
  have tA := strF_termA hR h0
  have tB := strF_termB hR h0
  have g := hR.f0G hn tA.1 tB.1 tA.2.1 tB.2.1 tA.2.2.2.2.1 tB.2.2.2.2.1
  rcases g with g | g
  · have hc : statesOf n H .C0 = 0 := by
      have : s(C 0, A 0) ∈ raw H ∨ s(C 0, A' 0) ∈ raw H := by
        rcases tA.1 with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h] at g; exact Or.inl g.1
        · rw [h] at g; exact Or.inr g.1
      simp [statesOf, this]
    intro e he
    simp only [pairsF0, hc, if_true, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact g.1
    · exact g.2
  · have hc : statesOf n H .C0 = 1 := by simp [statesOf, g.1, g.2.1]
    intro e he
    simp only [pairsF0, hc, one_ne_zero, if_false, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact g.2.2.1
    · exact g.2.2.2

theorem strF_fn (hR : StrFData n (raw H)) (hn : 1 ≤ n) :
    s(C n, endX (statesOf n H) n) ∈ raw H ∧ s(C n, endY (statesOf n H) n) ∈ raw H := by
  have hj : n - 1 < n := by omega
  have tX := strF_termA hR hj
  have tY := strF_termB hR hj
  rw [strF_endX, strF_endY]
  constructor
  · refine hR.fnG hn ?_ tX.2.2.2.2.2.1
    rcases tX.1 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  · refine hR.fnG hn ?_ tY.2.2.2.2.2.1
    rcases tY.1 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]

theorem strF_fixed (hR : StrFData n (raw H)) : ∀ e ∈ fixedEdges n, e ∈ raw H := by
  intro e he
  simp only [fixedEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hR.midA hi).1
    · exact strF_comm.1 (hR.midA hi).2
    · exact (hR.midB hi).1
    · exact strF_comm.1 (hR.midB hi).2
    · exact strF_comm.1 (hR.midC hi).1
    · exact (hR.midC hi).2
  · rcases he with rfl | rfl
    · exact strF_comm.1 (hR.midD (by omega) (by omega)).1
    · exact (hR.midD (by omega) (by omega)).2

theorem strF_sub (hR : StrFData n (raw H)) (hn : 1 ≤ n) : stateEdges n (statesOf n H) ⊆ raw H := by
  intro e he
  simp only [stateEdges, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((h | h) | ⟨i, hi, h | h⟩) | (rfl | rfl)
  · exact strF_fixed hR e h
  · exact strF_f0 hR hn e h
  · exact (strF_layer hR hi.1 (by omega)).1 e h
  · exact (strF_layer hR hi.1 (by omega)).2.1 e h
  · exact (strF_fn hR hn).1
  · exact (strF_fn hR hn).2

theorem strF_assign (n : ℕ) (H : Finset (Sym2 (Vtx n))) : IsAssignment n (statesOf n H) := by
  intro v
  cases v with
  | A i => by_cases hi : i < n <;> simp only [Var.Exists, Var.numValues, statesOf, interfaceState, hi] <;>
      split_ifs <;> simp_all
  | B i => by_cases hi : i < n <;> simp only [Var.Exists, Var.numValues, statesOf, interfaceState, hi] <;>
      split_ifs <;> simp_all
  | C0 => simp only [Var.Exists, Var.numValues, statesOf]; split_ifs <;> simp
  | D i => simp only [Var.Exists, Var.numValues, statesOf]; split_ifs <;> simp_all
  | E i => simp only [Var.Exists, Var.numValues, statesOf]; split_ifs <;> simp_all

end final

/-- Every tour of `G_n` is determined by its states, which form a valid assignment. -/
theorem tour_structure (n : ℕ) (hn : 1 ≤ n) (H : Finset (Sym2 (Vtx n))) (hH : IsTourOf (G n) H) :
    IsAssignment n (statesOf n H) ∧ ValidStates n (statesOf n H) ∧ tourOf n (statesOf n H) = H := by
  have hR := strF_data hn hH
  have hA := strF_assign n H
  have hV : ValidStates n (statesOf n H) := fun i hi1 hi => (strF_layer hR hi1 hi).2.2
  refine ⟨hA, hV, ?_⟩
  have hT := tourOf_isTour n hn _ hA hV
  have hsub : tourOf n (statesOf n H) ⊆ H := by
    intro e he
    unfold tourOf lift at he
    rw [Finset.mem_filter] at he
    have h2 := strF_sub hR hn he.2
    unfold raw at h2
    obtain ⟨e', he', heq⟩ := Finset.mem_image.1 h2
    rwa [Sym2.map.injective Subtype.val_injective heq] at he'
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hT.card_eq, hH.card_eq])

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) (H : Finset (Sym2 (Vtx n))) (hH : IsTourOf (G n) H) :
    IsAssignment n (statesOf n H) ∧ ValidStates n (statesOf n H) ∧ tourOf n (statesOf n H) = H := by
  apply TwoOptAllExp.TSP.tour_structure <;> assumption
