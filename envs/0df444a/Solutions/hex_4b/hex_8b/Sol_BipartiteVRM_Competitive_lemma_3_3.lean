-- Prove2me | solution 1 for BipartiteVRM.Competitive.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:19:58.527717+00:00
-- url     : https://prove2.me/submissions/1e28c3ef-c532-4c5c-9225-c4bf477a80ce

import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts

set_option autoImplicit false

open BipartiteVRM.Competitive

namespace OFF33

theorem chain_mem (A : Finset Vertex) (M : Matching) :
    ∀ l : List Vertex, l.IsChain (residualArc A M) → 2 ≤ l.length → ∀ v ∈ l, v ∈ A
  | [], _, h, _, _ => by simp at h
  | [_], _, h, _, _ => by simp at h
  | a :: b :: rest, hc, _, v, hv => by
    rw [List.isChain_cons_cons] at hc
    have hab := hc.1
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact hab.1
    · exact hab.2.1
    · exact chain_mem A M (b :: rest) hc.2 (by have := List.length_pos_of_mem hv; simp; omega) v (List.mem_cons_of_mem _ hv)

theorem mem_listsUpTo (A : Finset Vertex) :
    ∀ n (l : List Vertex), (∀ v ∈ l, v ∈ A) → l.length ≤ n → l ∈ listsUpTo A n
  | 0, l, _, hl => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [listsUpTo]
  | n + 1, [], _, _ => by simp [listsUpTo]
  | n + 1, a :: l, hA, hl => by
    simp only [listsUpTo, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    right
    refine ⟨(a, l), ⟨hA a (by simp), ?_⟩, rfl⟩
    exact mem_listsUpTo A n l (fun v hv => hA v (List.mem_cons_of_mem _ hv))
      (by simp at hl; omega)

theorem mem_augmentingPaths (A : Finset Vertex) (M : Matching) (r : ℕ) (P : List Vertex)
    (h : Augmenting A M r P) : P ∈ augmentingPaths A M r := by
  classical
  unfold augmentingPaths
  rw [Finset.mem_filter]
  refine ⟨?_, h⟩
  have hA := chain_mem A M P h.2.2.2.2.1 h.2.2.2.2.2
  apply mem_listsUpTo A _ P hA
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card (fun v hv => hA v (List.mem_toFinset.1 hv))

end OFF33

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (t : ℝ) (ht : stable I γ tie t) :
    ∀ r ∈ freeAt I γ tie t,
      (γ * age I (.inl r) t : WithTop ℝ) <
        minNetCost (I.arrived t) (edgeDistance I) γ (stateAt I γ tie t).off r ∧
      ∀ P, Augmenting (I.arrived t) (stateAt I γ tie t).off r P →
        minNetCost (I.arrived t) (edgeDistance I) γ (stateAt I γ tie t).off r ≤
          (netCost (edgeDistance I) γ (stateAt I γ tie t).off P : WithTop ℝ) := by
  classical
  obtain ⟨h1, h2, _, _, h5, _⟩ := Proof.stable_facts I γ hγ tie t ht.1
  have hA : I.arrived t = (stateAt I γ tie t).inserted := by
    ext v
    unfold Input.arrived
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hle⟩; exact h1 v hv hle
    · intro hv; exact h2 v hv
  intro r hr
  rw [hA]
  refine ⟨?_, fun P hP => ?_⟩
  · unfold minNetCost
    rw [Finset.lt_inf_iff (WithTop.coe_lt_top _)]
    intro P hP
    have hPa : Augmenting (stateAt I γ tie t).inserted (stateAt I γ tie t).off r P := by
      unfold augmentingPaths at hP
      exact (Finset.mem_filter.1 hP).2
    have := h5 r hr P hPa
    unfold age
    exact WithTop.coe_lt_coe.2 this
  · unfold minNetCost
    exact Finset.inf_le (OFF33.mem_augmentingPaths _ _ r P hP)
