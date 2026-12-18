-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.k4_avoid_edge_choice
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:07.168019+00:00
-- url     : https://prove2.me/submissions/ba8bebb2-2e44-49a9-8bb7-828eff01c33a

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} {u v z x : V}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (hux : u ≠ x) (hvx : v ≠ x) (hzx : z ≠ x)
    (hR : G.IsNClique 3 ({u, v, z} : Finset V))
    (hA : G.IsNClique 3 ({u, v, x} : Finset V))
    (hzxG : s(z, x) ∈ G.edgeSet)
    {T : Finset V}
    (hle1 : (triEdges T ∩ ({s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} : Finset (Sym2 V))).card ≤ 1) :
    ∃ F_O F_A : Finset V,
      G.IsNClique 3 F_O ∧ G.IsNClique 3 F_A ∧
      triEdges F_O ⊆ {s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} ∧
      triEdges F_A ⊆ {s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)} ∧
      (triEdges F_A ∩ triEdges F_O).card = 1 ∧
      Disjoint (triEdges T) (triEdges F_O) ∧
      Disjoint (triEdges T) (triEdges F_A) := by
  have huvG : s(u, v) ∈ G.edgeSet := triEdges_subset_edgeSet_of_isNClique hR
    (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩)
  have huzG : s(u, z) ∈ G.edgeSet := triEdges_subset_edgeSet_of_isNClique hR
    (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huz⟩)
  have hvzG : s(v, z) ∈ G.edgeSet := triEdges_subset_edgeSet_of_isNClique hR
    (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvz⟩)
  have huxG : s(u, x) ∈ G.edgeSet := triEdges_subset_edgeSet_of_isNClique hA
    (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux⟩)
  have hvxG : s(v, x) ∈ G.edgeSet := triEdges_subset_edgeSet_of_isNClique hA
    (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
  have hFuzx : G.IsNClique 3 ({u, z, x} : Finset V) := tri_of_edges_mem huzG huxG hzxG
  have hFvzx : G.IsNClique 3 ({v, z, x} : Finset V) := tri_of_edges_mem hvzG hvxG hzxG
  let K6 : Finset (Sym2 V) := {s(u, v), s(u, z), s(v, z), s(u, x), s(v, x), s(z, x)}
  have hsub_uvz : triEdges ({u, v, z} : Finset V) ⊆ K6 := by
    rw [triEdges_triple huv huz hvz]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [K6, Finset.mem_insert, Finset.mem_singleton]; rcases he with rfl | rfl | rfl <;> tauto
  have hsub_uvx : triEdges ({u, v, x} : Finset V) ⊆ K6 := by
    rw [triEdges_triple huv hux hvx]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [K6, Finset.mem_insert, Finset.mem_singleton]; rcases he with rfl | rfl | rfl <;> tauto
  have hsub_uzx : triEdges ({u, z, x} : Finset V) ⊆ K6 := by
    rw [triEdges_triple huz hux hzx]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [K6, Finset.mem_insert, Finset.mem_singleton]; rcases he with rfl | rfl | rfl <;> tauto
  have hsub_vzx : triEdges ({v, z, x} : Finset V) ⊆ K6 := by
    rw [triEdges_triple hvz hvx hzx]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [K6, Finset.mem_insert, Finset.mem_singleton]; rcases he with rfl | rfl | rfl <;> tauto
  have hcard1 : ∀ F₁ F₂ : Finset V, G.IsNClique 3 F₁ → G.IsNClique 3 F₂ → F₁ ≠ F₂ →
      ¬ Disjoint (triEdges F₁) (triEdges F₂) → (triEdges F₁ ∩ triEdges F₂).card = 1 :=
    fun F₁ F₂ h1 h2 hne hm => card_inter_triEdges_eq_one_of_ne_of_not_disjoint h1.card_eq h2.card_eq hne hm
  -- Helper: if triEdges T ∩ K6 ⊆ {e₀} and e₀ ∉ triEdges F and triEdges F ⊆ K6, then Disjoint (triEdges T) (triEdges F).
  have hdisj_of_avoid : ∀ (e₀ : Sym2 V) (F : Finset V),
      (∀ e ∈ triEdges T ∩ K6, e = e₀) → triEdges F ⊆ K6 → e₀ ∉ triEdges F →
      Disjoint (triEdges T) (triEdges F) := by
    intro e₀ F hall hFsub hnot
    rw [Finset.disjoint_left]
    intro e heT heF
    have hEq := hall e (Finset.mem_inter.mpr ⟨heT, hFsub heF⟩)
    exact hnot (hEq ▸ heF)
  by_cases hemp : (triEdges T ∩ K6).card = 0
  · have hd : Disjoint (triEdges T) K6 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hemp)
    refine ⟨{u, v, z}, {u, v, x}, hR, hA, hsub_uvz, hsub_uvx, ?_,
      hd.mono_right hsub_uvz, hd.mono_right hsub_uvx⟩
    refine hcard1 {u, v, x} {u, v, z} hA hR ?_ ?_
    · intro hEq
      have hx : x ∈ ({u, v, z} : Finset V) := hEq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · exact hux h.symm
      · exact hvx h.symm
      · exact hzx h.symm
    · exact fun hd' => Finset.disjoint_left.mp hd'
        (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩)
        (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩)
  · have h1 : (triEdges T ∩ K6).card = 1 := by
      change (triEdges T ∩ K6).card ≤ 1 at hle1
      omega
    obtain ⟨e₀, he₀eq⟩ := Finset.card_eq_one.mp h1
    have hall : ∀ e ∈ triEdges T ∩ K6, e = e₀ := fun e he => by
      rw [he₀eq, Finset.mem_singleton] at he; exact he
    have he₀_K6 : e₀ ∈ K6 := (Finset.mem_inter.mp (he₀eq ▸ Finset.mem_singleton_self e₀)).2
    have hnot_left : ∀ {a b : V} {F : Finset V}, a ∉ F → s(a, b) ∉ triEdges F :=
      fun ha h => ha (mem_triEdges_mk_iff.mp h).1
    have hnot_right : ∀ {a b : V} {F : Finset V}, b ∉ F → s(a, b) ∉ triEdges F :=
      fun hb h => hb (mem_triEdges_mk_iff.mp h).2.1
    simp only [K6, Finset.mem_insert, Finset.mem_singleton] at he₀_K6
    rcases he₀_K6 with rfl | rfl | rfl | rfl | rfl | rfl
    · -- e₀ = s(u, v): use {u, z, x} and {v, z, x}
      refine ⟨{u, z, x}, {v, z, x}, hFuzx, hFvzx, hsub_uzx, hsub_vzx, ?_,
        hdisj_of_avoid s(u, v) _ hall hsub_uzx (hnot_right (by simp [huv.symm, hvz, hvx])),
        hdisj_of_avoid s(u, v) _ hall hsub_vzx (hnot_left (by simp [huv, huz, hux]))⟩
      refine hcard1 {v, z, x} {u, z, x} hFvzx hFuzx ?_ ?_
      · intro hEq; have hv : v ∈ ({u, z, x} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h | h
        · exact huv h.symm
        · exact hvz h
        · exact hvx h
      · exact fun hd' => Finset.disjoint_left.mp hd'
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hzx⟩)
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hzx⟩)
    · -- e₀ = s(u, z): use {u, v, x} and {v, z, x}
      refine ⟨{u, v, x}, {v, z, x}, hA, hFvzx, hsub_uvx, hsub_vzx, ?_,
        hdisj_of_avoid s(u, z) _ hall hsub_uvx (hnot_right (by simp [huz.symm, hvz.symm, hzx])),
        hdisj_of_avoid s(u, z) _ hall hsub_vzx (hnot_left (by simp [huv, huz, hux]))⟩
      refine hcard1 {v, z, x} {u, v, x} hFvzx hA ?_ ?_
      · intro hEq; have hz : z ∈ ({u, v, x} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h
        · exact huz h.symm
        · exact hvz h.symm
        · exact hzx h
      · exact fun hd' => Finset.disjoint_left.mp hd'
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
    · -- e₀ = s(v, z): use {u, v, x} and {u, z, x}
      refine ⟨{u, v, x}, {u, z, x}, hA, hFuzx, hsub_uvx, hsub_uzx, ?_,
        hdisj_of_avoid s(v, z) _ hall hsub_uvx (hnot_right (by simp [huz.symm, hvz.symm, hzx])),
        hdisj_of_avoid s(v, z) _ hall hsub_uzx (hnot_left (by simp [huv.symm, hvz, hvx]))⟩
      refine hcard1 {u, z, x} {u, v, x} hFuzx hA ?_ ?_
      · intro hEq; have hz : z ∈ ({u, v, x} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h
        · exact huz h.symm
        · exact hvz h.symm
        · exact hzx h
      · exact fun hd' => Finset.disjoint_left.mp hd'
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux⟩)
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hux⟩)
    · -- e₀ = s(u, x): use {u, v, z} and {v, z, x}
      refine ⟨{u, v, z}, {v, z, x}, hR, hFvzx, hsub_uvz, hsub_vzx, ?_,
        hdisj_of_avoid s(u, x) _ hall hsub_uvz (hnot_right (by simp [hux.symm, hvx.symm, hzx.symm])),
        hdisj_of_avoid s(u, x) _ hall hsub_vzx (hnot_left (by simp [huv, huz, hux]))⟩
      refine hcard1 {v, z, x} {u, v, z} hFvzx hR ?_ ?_
      · intro hEq; have hx : x ∈ ({u, v, z} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · exact hux h.symm
        · exact hvx h.symm
        · exact hzx h.symm
      · exact fun hd' => Finset.disjoint_left.mp hd'
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvz⟩)
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvz⟩)
    · -- e₀ = s(v, x): use {u, v, z} and {u, z, x}
      refine ⟨{u, v, z}, {u, z, x}, hR, hFuzx, hsub_uvz, hsub_uzx, ?_,
        hdisj_of_avoid s(v, x) _ hall hsub_uvz (hnot_right (by simp [hux.symm, hvx.symm, hzx.symm])),
        hdisj_of_avoid s(v, x) _ hall hsub_uzx (hnot_left (by simp [huv.symm, hvz, hvx]))⟩
      refine hcard1 {u, z, x} {u, v, z} hFuzx hR ?_ ?_
      · intro hEq; have hx : x ∈ ({u, v, z} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · exact hux h.symm
        · exact hvx h.symm
        · exact hzx h.symm
      · exact fun hd' => Finset.disjoint_left.mp hd'
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huz⟩)
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huz⟩)
    · -- e₀ = s(z, x): use {u, v, z} and {u, v, x}
      refine ⟨{u, v, z}, {u, v, x}, hR, hA, hsub_uvz, hsub_uvx, ?_,
        hdisj_of_avoid s(z, x) _ hall hsub_uvz (hnot_right (by simp [hux.symm, hvx.symm, hzx.symm])),
        hdisj_of_avoid s(z, x) _ hall hsub_uvx (hnot_left (by simp [huz.symm, hvz.symm, hzx]))⟩
      refine hcard1 {u, v, x} {u, v, z} hA hR ?_ ?_
      · intro hEq; have hx : x ∈ ({u, v, z} : Finset V) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · exact hux h.symm
        · exact hvx h.symm
        · exact hzx h.symm
      · exact fun hd' => Finset.disjoint_left.mp hd'
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩)
          (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, huv⟩)
