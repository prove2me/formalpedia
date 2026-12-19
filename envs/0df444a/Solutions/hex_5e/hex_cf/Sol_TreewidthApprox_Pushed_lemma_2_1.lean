-- Prove2me | solution 1 for TreewidthApprox.Pushed.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:54:15.136551+00:00
-- url     : https://prove2.me/submissions/d804da04-b9a3-4d0d-af98-5e58a0fe51d0

import Mathlib
import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE
import Definitions.hex_a5.hex_ed.Def_TreewidthApprox_Pushed_Setting

namespace P1TW
open SimpleGraph

variable {T : Type} [DecidableEq T] (t : SimpleGraph T)

def Rs (s a b : T) : Prop := ∃ w : t.Walk a b, s ∉ w.support

lemma Rs_trans {s a b c : T} (h1 : Rs t s a b) (h2 : Rs t s b c) : Rs t s a c := by
  obtain ⟨w1, h1⟩ := h1; obtain ⟨w2, h2⟩ := h2
  exact ⟨w1.append w2, by rw [Walk.mem_support_append_iff]; tauto⟩

lemma Rs_symm {s a b : T} (h : Rs t s a b) : Rs t s b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by rwa [Walk.support_reverse, List.mem_reverse]⟩

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) (X : T → Finset V)

lemma L0 (hd : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X) (s : T) {w : V}
    (hw : w ∉ X s) {a b : T} (ha : w ∈ X a) (hb : w ∈ X b) : Rs t s a b := by
  have hr : t.Reachable a b := hd.1.isConnected.preconnected a b
  set p := hr.some.bypass
  have hp : p.IsPath := Walk.bypass_isPath _
  by_cases hs : s ∈ p.support
  · exfalso
    have := hd.2.2.2 a s b p hp hs
    exact hw (this (Finset.mem_inter.mpr ⟨ha, hb⟩))
  · exact ⟨p, hs⟩

lemma L1 (hd : RobertsonSeymour1986.GM5.IsTreeDecomposition G t X) (s : T) :
    ∀ {u v : V} (q : G.Walk u v), (∀ w ∈ q.support, w ∉ X s) →
      ∀ a b, u ∈ X a → v ∈ X b → Rs t s a b := by
  intro u v q
  induction q with
  | nil =>
    intro h a b ha hb
    exact L0 t G X hd s (h _ (by simp)) ha hb
  | @cons u w v hadj q ih =>
    intro h a b ha hb
    obtain ⟨r, hur, hwr⟩ := hd.2.2.1 u w hadj
    have h1 := L0 t G X hd s (h u (by simp)) ha hur
    have h2 := ih (fun x hx => h x (by simp [hx])) r b hwr hb
    exact Rs_trans t h1 h2

lemma first_step {s a : T} (p : t.Walk s a) (hp : p.IsPath) (hne : a ≠ s) :
    ∃ n, t.Adj s n ∧ Rs t s n a := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h q =>
    rw [Walk.cons_isPath_iff] at hp
    exact ⟨_, h, q, hp.2⟩

end P1TW

open SimpleGraph P1TW TreewidthApprox.Pushed in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (htw : RobertsonSeymour1986.GM5.TreewidthLE G k) (S : Finset V) :
    ∃ X : Finset V, X.card ≤ k + 1 ∧
      ∀ u : V, u ∉ X → 2 * (avoidComp G X u ∩ S).card ≤ S.card := by
  classical
  obtain ⟨T, hTf, t, X, hd, hwidth⟩ := htw
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ s : T, ∃ u, u ∉ X s ∧ S.card < 2 * (avoidComp G (X s) u ∩ S).card :=
    fun s => hcon (X s) (hwidth s)
  choose u hu hheavy using hbad
  -- a bag containing u s
  choose a ha using fun s => hd.2.1 (u s)
  have hne : ∀ s, a s ≠ s := by
    intro s h
    have h2 := ha s
    rw [h] at h2
    exact hu s h2
  -- the neighbour of s towards a s
  have hnb : ∀ s, ∃ n, t.Adj s n ∧ Rs t s n (a s) := by
    intro s
    have hr : t.Reachable s (a s) := hd.1.isConnected.preconnected s (a s)
    exact first_step t hr.some.bypass (Walk.bypass_isPath _) (hne s)
  choose n hadj hRn using hnb
  -- pigeonhole on edges
  have hcard : t.edgeFinset.card < (Finset.univ : Finset T).card := by
    have := hd.1.card_edgeFinset
    rw [Finset.card_univ]; omega
  obtain ⟨s, -, s', -, hss', heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun s => s(s, n s)) (by
      intro s _
      simp only [Finset.coe_univ, Set.mem_univ, Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
      exact hadj s)
  simp only [Sym2.eq_iff] at heq
  have hns : n s = s' ∧ n s' = s := by
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd h1 hss'
    · exact ⟨h2, h1.symm⟩
  -- a common S-vertex of the two heavy components
  have hinter : ((avoidComp G (X s) (u s) ∩ S) ∩ (avoidComp G (X s') (u s') ∩ S)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
    have h2 : (avoidComp G (X s) (u s) ∩ S) ∪ (avoidComp G (X s') (u s') ∩ S) ⊆ S :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have h3 := Finset.card_le_card h2
    have := hheavy s; have := hheavy s'
    omega
  obtain ⟨v, hv⟩ := hinter
  simp only [Finset.mem_inter, avoidComp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨⟨q1, hq1⟩, -⟩, ⟨q2, hq2⟩, -⟩ := hv
  obtain ⟨b, hb⟩ := hd.2.1 v
  have R1 : Rs t s s' b := by
    have := L1 t G X hd s q1 hq1 (a s) b (ha s) hb
    rw [← hns.1]; exact Rs_trans t (hRn s) this
  have R2 : Rs t s' s b := by
    have := L1 t G X hd s' q2 hq2 (a s') b (ha s') hb
    rw [← hns.2]; exact Rs_trans t (hRn s') this
  -- contradiction with uniqueness of paths
  obtain ⟨w1, hw1⟩ := R1
  obtain ⟨w2, hw2⟩ := R2
  have hadj' : t.Adj s' s := by have := hadj s; rw [hns.1] at this; exact this.symm
  set P1 : t.Path s' b := ⟨w1.bypass, Walk.bypass_isPath _⟩
  have hP1 : s ∉ P1.1.support := fun h => hw1 (Walk.support_bypass_subset _ h)
  have hw2p : (w2.bypass).IsPath := Walk.bypass_isPath _
  have hs'2 : s' ∉ (w2.bypass).support := fun h => hw2 (Walk.support_bypass_subset _ h)
  set P2 : t.Path s' b := ⟨Walk.cons hadj' w2.bypass, by
    rw [Walk.cons_isPath_iff]; exact ⟨hw2p, hs'2⟩⟩
  have := hd.1.IsAcyclic.path_unique P1 P2
  apply hP1
  rw [this]
  simp [P2]
