-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.nshape_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:26:55.631288+00:00
-- url     : https://prove2.me/submissions/ccb94183-9ce7-4411-a8b2-2b10a3e23429

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem solution (d : NData) :
    nshape d = true ↔ ∃ G : Network, dataOf G = d ∧ 0 < G.vertices ∧ 0 < G.players := by
  constructor
  · intro h
    obtain ⟨V, es, ps⟩ := d
    simp only [nshape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    simp only [nV, nE, nP, eT, eH, pS, pT] at h
    obtain ⟨⟨⟨hV, hP⟩, hE⟩, hPl⟩ := h
    have hT : ∀ e : Fin es.length, es[e.val].1 < V := fun e => by
      have := (hE e.val e.isLt).1; simpa [List.getD_eq_getElem _ _ e.isLt] using this
    have hH : ∀ e : Fin es.length, es[e.val].2.1 < V := fun e => by
      have := (hE e.val e.isLt).2; simpa [List.getD_eq_getElem _ _ e.isLt] using this
    have hS : ∀ i : Fin ps.length, ps[i.val].1 < V := fun i => by
      have := (hPl i.val i.isLt).1; simpa [List.getD_eq_getElem _ _ i.isLt] using this
    have hK : ∀ i : Fin ps.length, ps[i.val].2 < V := fun i => by
      have := (hPl i.val i.isLt).2; simpa [List.getD_eq_getElem _ _ i.isLt] using this
    refine ⟨Network.mk V es.length ps.length (fun e => ⟨_, hT e⟩) (fun e => ⟨_, hH e⟩)
      (fun i => ⟨_, hS i⟩) (fun i => ⟨_, hK i⟩) (fun e => es[e.val].2.2), ?_, hV, hP⟩
    simp only [dataOf, Prod.mk.injEq, true_and]
    constructor
    · apply List.ext_get <;> simp
    · apply List.ext_get <;> simp
  · rintro ⟨G, rfl, hV, hP⟩
    simp only [nshape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    simp only [nV, nE, nP, eT, eH, pS, pT, dataOf, List.length_ofFn]
    refine ⟨⟨⟨hV, hP⟩, ?_⟩, ?_⟩
    · intro e he
      rw [List.getD_eq_getElem _ _ (by simpa using he)]
      simp
    · intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
