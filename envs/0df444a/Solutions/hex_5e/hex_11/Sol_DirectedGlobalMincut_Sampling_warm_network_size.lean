-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.warm_network_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:36:17.8812+00:00
-- url     : https://prove2.me/submissions/314f9231-e833-475c-b15d-7d234283a002

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace WNS

variable {n m : ℕ}

lemma path_sub (G : Graph n m) (T : Finset (Fin m)) (e : Fin m) : pathEdges G T e ⊆ T := by
  classical
  unfold pathEdges
  exact Finset.filter_subset _ _

lemma tree_card {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (hT : IsTree G r T) :
    T.card + 1 = n := by
  obtain ⟨A, hv, hr, ha⟩ := hT
  subst hr ha
  have hc : A.arcs.card = (Finset.univ.erase A.root).card := by
    apply Finset.card_bij (fun a _ => G.head a)
    · intro a ha; simp [A.root_inDeg a ha]
    · intro a ha b hb hab
      obtain ⟨c, _, hc⟩ := A.inDeg_one (G.head a) (by simp [hv]) (A.root_inDeg a ha)
      exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm
    · intro v hvm
      obtain ⟨a, ⟨ha, hav⟩, _⟩ := A.inDeg_one v (by simp [hv]) (Finset.ne_of_mem_erase hvm)
      exact ⟨a, ha, hav⟩
  rw [hc, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have : 0 < n := Fin.pos A.root
  omega

lemma warm_arcs (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (a : WarmNode r T × WarmNode r T) :
    a ∈ (warmNetwork G r T q).graph.arcs ↔ warmAdj G r T a.1 a.2 := by
  simp [warmNetwork]

theorem size (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph.arcs.card =
      (G.arcs.filter (fun e => G.head e ≠ r)).card + ∑ e ∈ G.arcs, (pathEdges G T e).card := by
  classical
  let A1 := G.arcs.filter (fun e => G.head e ≠ r)
  let A2 := G.arcs.sigma (fun e => pathEdges G T e)
  have hA2 : A2.card = ∑ e ∈ G.arcs, (pathEdges G T e).card := Finset.card_sigma _ _
  rw [← hA2, ← Finset.card_disjSum]
  symm
  refine Finset.card_bij (fun a ha => match a, ha with
    | Sum.inl e, h => ((.inl ⟨G.head e, (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 h)).2⟩ :
        WarmNode r T), (.inr (.inl e) : WarmNode r T))
    | Sum.inr ⟨e, f⟩, h => ((.inr (.inl e) : WarmNode r T),
        (.inr (.inr ⟨f, path_sub G T e (Finset.mem_sigma.1 (Finset.inr_mem_disjSum.1 h)).2⟩) :
          WarmNode r T))) ?_ ?_ ?_
  · rintro (e | ⟨e, f⟩) h
    · have h' := Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 h)
      rw [warm_arcs]
      exact ⟨h'.1, rfl⟩
    · have h' := Finset.mem_sigma.1 (Finset.inr_mem_disjSum.1 h)
      rw [warm_arcs]
      exact h'
  · rintro (e | ⟨e, f⟩) h (e' | ⟨e', f'⟩) h' hEq
    · simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at hEq
      rw [hEq.2]
    · simp at hEq
    · simp at hEq
    · simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      rfl
  · rintro ⟨x, y⟩ hxy
    rw [warm_arcs] at hxy
    rcases x with v | e | f <;> rcases y with v' | e' | f' <;> simp only [warmAdj] at hxy
    · obtain ⟨he, hv⟩ := hxy
      refine ⟨Sum.inl e', Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨he, hv ▸ v.2⟩), ?_⟩
      simp only [Prod.mk.injEq, and_true]
      congr 1
      exact Subtype.ext hv
    · obtain ⟨he, hf⟩ := hxy
      exact ⟨Sum.inr ⟨e, f'.1⟩, Finset.inr_mem_disjSum.2 (Finset.mem_sigma.2 ⟨he, hf⟩), rfl⟩

theorem size_le (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) : (warmNetwork G r T q).graph.arcs.card ≤ m * n := by
  classical
  rw [size]
  have h1 : (G.arcs.filter (fun e => G.head e ≠ r)).card ≤ m :=
    (Finset.card_filter_le _ _).trans (by simpa using Finset.card_le_univ G.arcs)
  have h2 : ∑ e ∈ G.arcs, (pathEdges G T e).card ≤ ∑ _e ∈ G.arcs, T.card :=
    Finset.sum_le_sum (fun e _ => Finset.card_le_card (path_sub G T e))
  have h3 : ∑ _e ∈ G.arcs, T.card ≤ m * T.card := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ G.arcs)
  have hc := tree_card hT
  have : m * n = m + m * T.card := by rw [← hc]; ring
  omega

end WNS

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph.arcs.card =
      (G.arcs.filter (fun e => G.head e ≠ r)).card + ∑ e ∈ G.arcs, (pathEdges G T e).card ∧
    (warmNetwork G r T q).graph.arcs.card ≤ m * n :=
  ⟨WNS.size G r T q, WNS.size_le G r T hT q⟩
