-- Prove2me | solution 1 for BipartiteVRM.Competitive.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:57:34.90544+00:00
-- url     : https://prove2.me/submissions/c8b6f56b-caf9-46a5-b16d-11c2cd25026c

import Theorems.hex_a9.hex_85.Thm_BipartiteVRM_Competitive_Proof_step_cases

set_option autoImplicit false

open BipartiteVRM.Competitive

namespace L41

theorem taDistance_triangle {X : Type*} [MetricSpace X] (I : Input X) (u v w : Vertex) :
    taDistance I u w ≤ taDistance I u v + taDistance I v w := by
  unfold taDistance
  have h1 := dist_triangle (I.location u) (I.location v) (I.location w)
  have h2 := abs_sub_le (I.arrival u) (I.arrival v) (I.arrival w)
  linarith

theorem taDistance_self {X : Type*} [MetricSpace X] (I : Input X) (u : Vertex) :
    taDistance I u u = 0 := by
  simp [taDistance]

theorem edgeDistance_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance
  positivity

theorem pairEdge_spec (u v : Vertex) (e : Edge) (h : pairEdge u v = some e) :
    (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1) := by
  rcases u with r | s <;> rcases v with r' | s' <;> simp [pairEdge] at h <;> subst h <;> simp

theorem pairEdge_dist {X : Type*} [MetricSpace X] (I : Input X) (u v : Vertex) (e : Edge)
    (h : pairEdge u v = some e) : edgeDistance I e = taDistance I u v := by
  rcases pairEdge_spec u v e h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold edgeDistance taDistance
    rw [dist_comm, abs_sub_comm]

theorem mem_pathEdges (L : List Vertex) (e : Edge) (he : e ∈ pathEdges L) :
    (Sum.inl e.1 : Vertex) ∈ L ∧ (Sum.inr e.2 : Vertex) ∈ L := by
  unfold pathEdges at he
  rw [List.mem_toFinset, List.mem_filterMap] at he
  obtain ⟨⟨a, b⟩, hab, hpe⟩ := he
  have ha : a ∈ L := (List.of_mem_zip hab).1
  have hb : b ∈ L := List.mem_of_mem_tail (List.of_mem_zip hab).2
  rcases pairEdge_spec a b e hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hb, ha⟩

theorem pathEdges_cons_cons (u v : Vertex) (rest : List Vertex) (e : Edge)
    (h : pairEdge u v = some e) :
    pathEdges (u :: v :: rest) = insert e (pathEdges (v :: rest)) := by
  unfold pathEdges
  simp [h]

/-- Triangle inequality for the TA distance along a simple bipartite path. -/
theorem path_triangle {X : Type*} [MetricSpace X] (I : Input X) :
    ∀ (L : List Vertex) (u w : Vertex), (u :: L).Nodup →
      (u :: L).IsChain (fun a b => pairEdge a b ≠ none) → (u :: L).getLast? = some w →
      taDistance I u w ≤ ∑ e ∈ pathEdges (u :: L), edgeDistance I e
  | [], u, w, _, _, hw => by
      simp at hw; subst hw
      rw [taDistance_self]
      exact Finset.sum_nonneg (fun e _ => edgeDistance_nonneg I e)
  | v :: rest, u, w, hnd, hch, hw => by
      rw [List.isChain_cons_cons] at hch
      obtain ⟨hpe, hch'⟩ := hch
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hpe
      have hnd' : (v :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hu : u ∉ v :: rest := (List.nodup_cons.mp hnd).1
      have hw' : (v :: rest).getLast? = some w := by
        rw [List.getLast?_cons_cons] at hw; exact hw
      have ih := path_triangle I rest v w hnd' hch' hw'
      have hnot : e ∉ pathEdges (v :: rest) := by
        intro hm
        obtain ⟨h1, h2⟩ := mem_pathEdges _ e hm
        rcases pairEdge_spec u v e he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu h1
        · exact hu h2
      rw [pathEdges_cons_cons u v rest e he, Finset.sum_insert hnot, pairEdge_dist I u v e he]
      linarith [taDistance_triangle I u v w]

theorem augmenting_dist_le {X : Type*} [MetricSpace X] (I : Input X) (A : Finset Vertex)
    (M : Matching) (r s : ℕ) (P : List Vertex) (hP : Augmenting A M r P)
    (hs : terminal P = some s) :
    edgeDistance I (r, s) ≤ ∑ e ∈ pathEdges P, edgeDistance I e := by
  obtain ⟨hnd, hhead, -, ⟨s', hlast, -⟩, hch, -⟩ := hP
  have hss : s' = s := by
    unfold terminal at hs; rw [hlast] at hs; simpa using hs
  subst hss
  cases P with
  | nil => simp at hhead
  | cons u L =>
    simp at hhead; subst hhead
    have hch' : (Sum.inl r :: L).IsChain (fun a b => pairEdge a b ≠ none) := by
      refine hch.imp ?_
      intro a b hab
      obtain ⟨-, -, hm⟩ := hab
      rcases a with a | a <;> rcases b with b | b <;> simp_all [pairEdge]
    exact path_triangle I L _ _ hnd hch' hlast

theorem matchingDistance_augment {X : Type*} [MetricSpace X] (I : Input X) (M : Matching)
    (P : List Vertex) :
    matchingDistance I (augment M P) = matchingDistance I M -
      (∑ e ∈ pathEdges P ∩ M, edgeDistance I e) + ∑ e ∈ pathEdges P \ M, edgeDistance I e := by
  unfold matchingDistance augment
  have hdisj : Disjoint (M \ pathEdges P) (pathEdges P \ M) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx').1
  rw [Finset.sum_union hdisj]
  have h := Finset.sum_inter_add_sum_sdiff M (pathEdges P) (edgeDistance I)
  rw [Finset.inter_comm] at h
  linarith

theorem pathEdges_split {X : Type*} [MetricSpace X] (I : Input X) (M : Matching)
    (P : List Vertex) :
    ∑ e ∈ pathEdges P, edgeDistance I e =
      (∑ e ∈ pathEdges P ∩ M, edgeDistance I e) + ∑ e ∈ pathEdges P \ M, edgeDistance I e :=
  (Finset.sum_inter_add_sum_sdiff _ _ _).symm

noncomputable def S1 {X : Type*} [MetricSpace X] (I : Input X) (E : List MatchEvent) : ℝ :=
  (E.map (fun ev => edgeDistance I (ev.request, ev.server))).sum

noncomputable def WW {X : Type*} [MetricSpace X] (I : Input X) (E : List MatchEvent) : ℝ :=
  (E.map (fun ev => ev.time - I.arrival (.inl ev.request))).sum

theorem invariant {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (n : ℕ) :
    (γ - 1) * S1 I (state I γ tie n).output +
      (γ + 1) * matchingDistance I (state I γ tie n).off ≤
      2 * γ * WW I (state I γ tie n).output := by
  induction n with
  | zero =>
    simp [state, history, initialView, S1, WW, matchingDistance]
  | succ n ih =>
    rcases Proof.step_cases I γ hγ tie n with ⟨hoff, hout⟩ | ⟨r, s, P, hP, hs, hoff, hout, hcost⟩
    · rw [hoff, hout]; exact ih
    · rw [hoff, hout]
      have hd := augmenting_dist_le I _ _ r s P hP hs
      rw [pathEdges_split I (state I γ tie n).off P] at hd
      rw [matchingDistance_augment]
      simp only [S1, WW, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at ih ⊢
      unfold netCost at hcost
      set Dm := ∑ e ∈ pathEdges P ∩ (state I γ tie n).off, edgeDistance I e
      set Dp := ∑ e ∈ pathEdges P \ (state I γ tie n).off, edgeDistance I e
      have hmul : (γ - 1) * edgeDistance I (r, s) ≤ (γ - 1) * (Dm + Dp) :=
        mul_le_mul_of_nonneg_left hd (by linarith)
      nlinarith

end L41

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    ALG I γ tie ≤ (2 + 2 * γ / (γ - 1)) * requestWaiting I γ tie := by
  have hinv := L41.invariant I γ hγ tie (stopIndex I γ tie)
  have hout : output I γ tie = (state I γ tie (stopIndex I γ tie)).output := rfl
  have hD : 0 ≤ matchingDistance I (state I γ tie (stopIndex I γ tie)).off :=
    Finset.sum_nonneg (fun e _ => L41.edgeDistance_nonneg I e)
  rw [← hout] at hinv
  have hγ1 : 0 < γ - 1 := by linarith
  have hS1 : L41.S1 I (output I γ tie) ≤ 2 * γ / (γ - 1) * requestWaiting I γ tie := by
    have : (γ - 1) * L41.S1 I (output I γ tie) ≤ 2 * γ * requestWaiting I γ tie := by
      have h2 : 0 ≤ (γ + 1) * matchingDistance I (state I γ tie (stopIndex I γ tie)).off := by
        positivity
      have hw : L41.WW I (output I γ tie) = requestWaiting I γ tie := rfl
      rw [hw] at hinv
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ1]
    linarith
  have hALG : ALG I γ tie ≤ L41.S1 I (output I γ tie) + 2 * requestWaiting I γ tie := by
    unfold ALG L41.S1 requestWaiting
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    apply List.sum_le_sum
    intro ev _
    unfold edgeDistance taDistance
    have := le_abs_self (I.arrival (.inl ev.request) - I.arrival (.inr ev.server))
    simp only
    linarith
  calc ALG I γ tie ≤ L41.S1 I (output I γ tie) + 2 * requestWaiting I γ tie := hALG
    _ ≤ 2 * γ / (γ - 1) * requestWaiting I γ tie + 2 * requestWaiting I γ tie := by linarith
    _ = (2 + 2 * γ / (γ - 1)) * requestWaiting I γ tie := by ring
