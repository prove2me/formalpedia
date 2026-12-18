-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tet_destruct_around_face
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:08.406265+00:00
-- url     : https://prove2.me/submissions/89ed8de9-513b-4b63-aaea-8a39768b3e29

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Theorems.hex_b1.hex_5b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_edgesVertexDisjoint_mk_iff

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {u T : Finset V} {e₁ e₂ : Sym2 V}
    (hu : u.card = 4) (hT : T.card = 3) (hTu : T ⊆ u)
    (he₁ : e₁ ∈ tetEdges u) (he₂ : e₂ ∈ tetEdges u)
    (hvd : EdgesVertexDisjoint e₁ e₂) :
    ∃ a b z x : V,
      a ≠ b ∧ a ≠ z ∧ a ≠ x ∧ b ≠ z ∧ b ≠ x ∧ z ≠ x ∧
      u = {a, b, z, x} ∧ T = {a, b, z} ∧
      ((e₁ = s(a, b) ∧ e₂ = s(z, x)) ∨ (e₁ = s(z, x) ∧ e₂ = s(a, b))) := by
  obtain ⟨p, hpu, q, hqu, hpq, rfl⟩ := mem_tetEdges_iff.mp he₁
  obtain ⟨r, hru, s, hsu, hrs, rfl⟩ := mem_tetEdges_iff.mp he₂
  obtain ⟨hpr, hps, hqr, hqs⟩ := edgesVertexDisjoint_mk_iff.mp hvd
  have hcard4 : ({p, q, r, s} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hrs]
    · simp [hqr, hqs]
    · simp [hpq, hpr, hps]
  have hueq : u = {p, q, r, s} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hu, hcard4])).symm
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hsdiff_card : (u \ T).card = 1 := by
    have hdisj : Disjoint (u \ T) T := Finset.sdiff_disjoint
    have hunion : (u \ T) ∪ T = u := Finset.sdiff_union_of_subset hTu
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hu, hT] at hsum
    omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hw_mem : w ∈ u \ T := hw_eq ▸ Finset.mem_singleton_self w
  rw [Finset.mem_sdiff] at hw_mem
  have hTeq_erase : T = u.erase w := by
    ext v
    simp only [Finset.mem_erase]
    constructor
    · intro hvT
      refine ⟨fun hvw => hw_mem.2 (hvw ▸ hvT), hTu hvT⟩
    · rintro ⟨hvw, hvu⟩
      by_contra hvT
      have hvs : v ∈ u \ T := Finset.mem_sdiff.mpr ⟨hvu, hvT⟩
      rw [hw_eq, Finset.mem_singleton] at hvs
      exact hvw hvs
  have hwu : w ∈ ({p, q, r, s} : Finset V) := hueq ▸ hw_mem.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwu
  rcases hwu with hwp | hwq | hwr | hws
  · subst hwp
    refine ⟨r, s, q, w, hrs, hqr.symm, hpr.symm, hqs.symm, hps.symm, hpq.symm, ?_, ?_, ?_⟩
    · rw [hueq]; ext v; simp; tauto
    · rw [hTeq_erase, hueq]; ext v
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvp, rfl | rfl | rfl | rfl⟩
        · exact (hvp rfl).elim
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hpr.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hps.symm, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hpq.symm, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨Sym2.eq_swap, rfl⟩
  · subst hwq
    refine ⟨r, s, p, w, hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm, hpq, ?_, ?_, ?_⟩
    · rw [hueq]; ext v; simp; tauto
    · rw [hTeq_erase, hueq]; ext v
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvq, rfl | rfl | rfl | rfl⟩
        · exact Or.inr (Or.inr rfl)
        · exact (hvq rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hqr.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hqs.symm, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hpq, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · subst hwr
    refine ⟨p, q, s, w, hpq, hps, hpr, hqs, hqr, hrs.symm, ?_, ?_, ?_⟩
    · rw [hueq]; ext v; simp; tauto
    · rw [hTeq_erase, hueq]; ext v
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvr, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (hvr rfl).elim
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hpr, Or.inl rfl⟩
        · exact ⟨hqr, Or.inr (Or.inl rfl)⟩
        · exact ⟨hrs.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact Or.inl ⟨rfl, Sym2.eq_swap⟩
  · subst hws
    refine ⟨p, q, r, w, hpq, hpr, hps, hqr, hqs, hrs, hueq, ?_, ?_⟩
    · rw [hTeq_erase, hueq]; ext v
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvs, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hvs rfl).elim
      · rintro (rfl | rfl | rfl)
        · exact ⟨hps, Or.inl rfl⟩
        · exact ⟨hqs, Or.inr (Or.inl rfl)⟩
        · exact ⟨hrs, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact Or.inl ⟨rfl, rfl⟩
