-- Prove2me | solution 1 for TwoOptAllExp.TSP.observation_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:37:11.55613+00:00
-- url     : https://prove2.me/submissions/57929528-b6e5-4572-8cc6-2b4653071410

import Mathlib
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Definitions.hex_ac.hex_e0.Def_TwoOptAllExp_TSP_Construction

namespace TwoOptAllExp.TSP

open Pt

theorem obs8_degree_eq (n : ℕ) (hn : 1 ≤ n) (v : Vtx n) :
    (G n).degree v = ((vertices n).filter (fun p => (wtP n v.1 p).isSome)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset, G_adj_iff n hn] at hu
    exact Finset.mem_filter.2 ⟨u.2, hu⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro p hp
    obtain ⟨hpv, hp⟩ := Finset.mem_filter.1 hp
    exact ⟨⟨p, hpv⟩, by rw [SimpleGraph.mem_neighborFinset, G_adj_iff n hn]; exact hp, rfl⟩

theorem obs8_three {n : ℕ} {x a b c : Pt} (ha : a ∈ vertices n) (hb : b ∈ vertices n)
    (hc : c ∈ vertices n) (hxa : (wtP n x a).isSome) (hxb : (wtP n x b).isSome)
    (hxc : (wtP n x c).isSome) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ ((vertices n).filter (fun p => (wtP n x p).isSome)).card := by
  have : ({a, b, c} : Finset Pt) ⊆ (vertices n).filter (fun p => (wtP n x p).isSome) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp_all
  have h3 : ({a, b, c} : Finset Pt).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]),
      Finset.card_singleton]
  exact h3 ▸ Finset.card_le_card this

theorem obs8_two {n : ℕ} {x a b : Pt} (hab : a ≠ b)
    (h : ∀ p, p ∈ vertices n ∧ (wtP n x p).isSome ↔ p = a ∨ p = b) :
    ((vertices n).filter (fun p => (wtP n x p).isSome)).card = 2 := by
  have : (vertices n).filter (fun p => (wtP n x p).isSome) = {a, b} := by
    ext p; rw [Finset.mem_filter, h p]; simp
  rw [this, Finset.card_pair hab]

theorem obs8_deg (n : ℕ) (hn : 1 ≤ n) (v : Vtx n) :
    (G n).degree v = 2 ↔
      v.1.1 = Kind.A2 ∨ v.1.1 = Kind.B2 ∨ v.1.1 = Kind.C2 ∨ v.1.1 = Kind.D2 := by
  obtain ⟨⟨k, i⟩, hv⟩ := v
  have hv' := mem_vertices_iff.1 hv
  rw [obs8_degree_eq n hn]
  simp only
  cases k
  case A =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := obs8_three (n := n) (x := (Kind.A, i)) (a := (Kind.A2, i)) (b := (Kind.C, i)) (c := (Kind.C1, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have := obs8_three (n := n) (x := (Kind.A, m + 1)) (a := (Kind.A2, m + 1)) (b := (Kind.C1, m + 1)) (c := (Kind.D, m + 1)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case A2 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_true, true_or, iff_true]
    exact obs8_two (a := (Kind.A, i)) (b := (Kind.A1, i)) (by simp) (by rintro ⟨k, j⟩; cases k <;> simp [mem_vertices_iff, IsVertex, wtP, wtO] <;> omega)
  case A1 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := obs8_three (n := n) (x := (Kind.A1, i)) (a := (Kind.A2, i)) (b := (Kind.C, i)) (c := (Kind.C1, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have := obs8_three (n := n) (x := (Kind.A1, m + 1)) (a := (Kind.A2, m + 1)) (b := (Kind.D, m + 1)) (c := (Kind.A1, m)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case B =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := obs8_three (n := n) (x := (Kind.B, i)) (a := (Kind.B2, i)) (b := (Kind.C, i)) (c := (Kind.C1, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have := obs8_three (n := n) (x := (Kind.B, m + 1)) (a := (Kind.B2, m + 1)) (b := (Kind.B1, m)) (c := (Kind.E, m + 1)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case B2 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_true, true_or, iff_true]
    exact obs8_two (a := (Kind.B, i)) (b := (Kind.B1, i)) (by simp) (by rintro ⟨k, j⟩; cases k <;> simp [mem_vertices_iff, IsVertex, wtP, wtO] <;> omega)
  case B1 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := obs8_three (n := n) (x := (Kind.B1, i)) (a := (Kind.B2, i)) (b := (Kind.C, i)) (c := (Kind.C1, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have := obs8_three (n := n) (x := (Kind.B1, m + 1)) (a := (Kind.B2, m + 1)) (b := (Kind.B, m)) (c := (Kind.E, m + 1)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case C =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := obs8_three (n := n) (x := (Kind.C, i)) (a := (Kind.C2, i)) (b := (Kind.A, i)) (c := (Kind.A1, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
    rcases Nat.lt_or_ge i n with h1 | h1
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have := obs8_three (n := n) (x := (Kind.C, m + 1)) (a := (Kind.C2, m + 1)) (b := (Kind.E, m + 1)) (c := (Kind.B1, m)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv', h1] <;> omega) (by subst_vars; simp [wtP, wtO, hv', h1] <;> omega) (by subst_vars; simp [wtP, wtO, hv', h1] <;> omega) (by simp) (by simp) (by simp); omega
    · have hi : i = n := by omega
      subst hi; obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have := obs8_three (n := m + 1) (x := (Kind.C, m + 1)) (a := (Kind.A, m)) (b := (Kind.A1, m)) (c := (Kind.B, m)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case C2 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_true, true_or, iff_true]
    exact obs8_two (a := (Kind.C, i)) (b := (Kind.C1, i)) (by simp) (by rintro ⟨k, j⟩; cases k <;> simp [mem_vertices_iff, IsVertex, wtP, wtO] <;> omega)
  case C1 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := obs8_three (n := n) (x := (Kind.C1, i)) (a := (Kind.C2, i)) (b := (Kind.A, i)) (c := (Kind.A1, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have := obs8_three (n := n) (x := (Kind.C1, m + 1)) (a := (Kind.C2, m + 1)) (b := (Kind.D, m + 1)) (c := (Kind.A, m + 1)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case D =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    have := obs8_three (n := n) (x := (Kind.D, i)) (a := (Kind.D2, i)) (b := (Kind.C1, i)) (c := (Kind.A, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case D2 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_true, true_or, iff_true]
    exact obs8_two (a := (Kind.D, i)) (b := (Kind.D1, i)) (by simp) (by rintro ⟨k, j⟩; cases k <;> simp [mem_vertices_iff, IsVertex, wtP, wtO] <;> omega)
  case D1 =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    have := obs8_three (n := n) (x := (Kind.D1, i)) (a := (Kind.D2, i)) (b := (Kind.E, i)) (c := (Kind.B1, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega
  case E =>
    simp only [IsVertex, decide_eq_true_eq] at hv'
    simp only [reduceCtorEq, or_false, iff_false]
    have := obs8_three (n := n) (x := (Kind.E, i)) (a := (Kind.C, i)) (b := (Kind.D1, i)) (c := (Kind.B, i)) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; rw [mem_vertices_iff]; simp [IsVertex] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by subst_vars; simp [wtP, wtO, hv'] <;> omega) (by simp) (by simp) (by simp); omega

theorem obs8_forced {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v u : V)
    [Fintype (G.neighborSet v)] (H : Finset (Sym2 V)) (hsub : ∀ e ∈ H, e ∈ G.edgeSet)
    (hdeg : (H.filter (fun e => v ∈ e)).card = 2) (hv : G.degree v = 2) (hadj : G.Adj v u) :
    s(v, u) ∈ H := by
  classical
  set T := (G.neighborFinset v).image (fun w => s(v, w)) with hTdef
  have hT : T.card = 2 := by
    rw [hTdef, Finset.card_image_of_injective _ (fun a b h => Sym2.congr_right.1 h),
      SimpleGraph.card_neighborFinset_eq_degree, hv]
  have hST : H.filter (fun e => v ∈ e) ⊆ T := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he1, hve⟩ := he
    have hE := hsub e he1
    revert he1 hve hE
    refine Sym2.ind (fun a b => ?_) e
    intro he1 hve hE
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    · exact Finset.mem_image.2 ⟨b, by simpa using hE, rfl⟩
    · exact Finset.mem_image.2 ⟨a, by simpa [SimpleGraph.adj_comm] using hE, Sym2.eq_swap⟩
  have heq := Finset.eq_of_subset_of_card_le hST (by omega)
  have hu : s(v, u) ∈ T := Finset.mem_image.2 ⟨u, by simpa using hadj, rfl⟩
  rw [← heq] at hu
  exact (Finset.mem_filter.1 hu).1

theorem observation_8_proof (n : ℕ) (hn : 1 ≤ n) :
    (∀ v : Vtx n, (G n).degree v = 2 ↔
      v.1.1 = Kind.A2 ∨ v.1.1 = Kind.B2 ∨ v.1.1 = Kind.C2 ∨ v.1.1 = Kind.D2) ∧
    ∀ H : Finset (Sym2 (Vtx n)), IsTourOf (G n) H →
      ∀ u v : Vtx n, (G n).degree v = 2 → (G n).Adj v u → s(v, u) ∈ H :=
  ⟨fun v => obs8_deg n hn v, fun H hH u v hv hadj =>
    obs8_forced (G n) v u H hH.subset (hH.deg v) hv hadj⟩

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ v : Vtx n, (G n).degree v = 2 ↔
      v.1.1 = Kind.A2 ∨ v.1.1 = Kind.B2 ∨ v.1.1 = Kind.C2 ∨ v.1.1 = Kind.D2) ∧
    ∀ H : Finset (Sym2 (Vtx n)), IsTourOf (G n) H →
      ∀ u v : Vtx n, (G n).degree v = 2 → (G n).Adj v u → s(v, u) ∈ H := by
  apply TwoOptAllExp.TSP.observation_8_proof <;> assumption
