-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.augEdges_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:36.287751+00:00
-- url     : https://prove2.me/submissions/b2e24a1b-2476-4ecd-b72d-d515a843b318

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Theorems.hex_15.hex_4c.Thm_Contrib_MaxFlowMinCut_exists_nodup_chain
public import Theorems.hex_2f.hex_e3.Thm_Contrib_MaxFlowMinCut_pairs_antisymm
public import Theorems.hex_1f.hex_83.Thm_Contrib_MaxFlowMinCut_pairs_rel
public import Theorems.hex_37.hex_7a.Thm_Contrib_MaxFlowMinCut_degree_balance
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution {Net : Network N} (F : Flow Net) (hreach : Reaches Net F Net.t) :
    ∃ (P : Finset (N × N)) (δ : ℝ), 0 < δ ∧
      (∀ p ∈ P, δ ≤ Net.cap p.1 p.2 - F.f p.1 p.2) ∧
      (∀ u v, (u, v) ∈ P → (v, u) ∉ P) ∧
      (∀ u, (∑ v, (if (u, v) ∈ P then (1 : ℝ) else 0))
              - (∑ v, if (v, u) ∈ P then (1 : ℝ) else 0)
            = (if u = Net.s then 1 else 0) - (if u = Net.t then 1 else 0)) := by
  -- (A) simple residual s→t path
  obtain ⟨l, hchain, hhead, hlast, hnd⟩ := exists_nodup_chain hreach Net.st
  set P := pairs l with hP
  -- l has ≥ 2 elements, so P is nonempty
  have hl2 : l.zip l.tail ≠ [] := by
    intro he
    -- zip empty ⇒ l.tail = [] ⇒ l = [] or singleton ⇒ head = last ⇒ s = t
    have htail : l.tail = [] := by
      cases l with
      | nil => simp_all
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b t' => simp [List.zip_cons_cons] at he
    have : l.length ≤ 1 := by
      cases l with
      | nil => simp
      | cons a t => simp only [List.tail_cons] at htail; simp [htail]
    interval_cases h : l.length
    · exact absurd (List.length_eq_zero_iff.mp h ▸ hhead) (by simp)
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      simp only [List.head?_cons, List.getLast?_singleton] at hhead hlast
      exact Net.st (by rw [← Option.some_inj.mp hhead, ← Option.some_inj.mp hlast])
  have hPne : P.Nonempty := by
    rw [hP, pairs]
    obtain ⟨e, es, hz⟩ := List.exists_cons_of_ne_nil hl2
    rw [hz]; exact ⟨e, by simp⟩
  -- every edge of P is a residual edge
  have hpos : ∀ p ∈ P, 0 < Net.cap p.1 p.2 - F.f p.1 p.2 := by
    intro p hp
    have hr : ResStep Net F p.1 p.2 :=
      pairs_rel l hchain (u := p.1) (v := p.2) (by rw [← hP]; simpa using hp)
    exact hr
  refine ⟨P, P.inf' hPne (fun p => Net.cap p.1 p.2 - F.f p.1 p.2), ?_, ?_, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; exact hpos
  · intro p hp; exact Finset.inf'_le _ hp
  · intro u v huv; exact pairs_antisymm l hnd huv
  · intro u
    have hb := degree_balance l hnd u
    rw [hP, hb, hhead, hlast]
    simp only [Option.some.injEq, eq_comm]
end Contrib.MaxFlowMinCut
