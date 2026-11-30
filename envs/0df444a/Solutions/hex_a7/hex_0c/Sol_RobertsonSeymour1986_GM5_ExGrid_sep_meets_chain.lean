-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.sep_meets_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:06.039907+00:00
-- url     : https://prove2.me/submissions/025a9c15-820d-4879-9273-a6d1e0f9c6ad

import Mathlib
import Definitions.hex_47.hex_44.Def_Menger_Linkage

namespace ExGrid_smc_aux

theorem exists_walk {V : Type} (G : SimpleGraph V) :
    ∀ (t : List V) (a : V), List.IsChain G.Adj (a :: t) →
      ∃ w : G.Walk a ((a :: t).getLast (List.cons_ne_nil a t)), ∀ x ∈ w.support, x ∈ a :: t
  | [], a, _ => ⟨SimpleGraph.Walk.nil, by simp⟩
  | b :: t, a, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨w, hw⟩ := exists_walk G t b h.2
    refine ⟨(SimpleGraph.Walk.cons h.1 w).copy rfl (by rw [List.getLast_cons_cons]), ?_⟩
    intro x hx
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons] at hx
    rcases List.mem_cons.1 hx with h1 | h1
    · simp [h1]
    · exact List.mem_cons_of_mem _ (hw x h1)

end ExGrid_smc_aux

theorem solution {V : Type} [DecidableEq V] (G : SimpleGraph V) (U S T W : Finset V)
    (hW : Menger.IsABSep G U S T W) (p : List V) (hp : p ≠ []) (hc : List.IsChain G.Adj p)
    (hU : ∀ v ∈ p, v ∈ U) (hs : ∃ a, p.head? = some a ∧ a ∈ S)
    (ht : ∃ b, p.getLast? = some b ∧ b ∈ T) : ∃ w ∈ W, w ∈ p := by
  obtain ⟨a, ha, haS⟩ := hs
  obtain ⟨b, hb, hbT⟩ := ht
  cases p with
  | nil => exact absurd rfl hp
  | cons a' t =>
    simp at ha
    subst ha
    obtain ⟨w, hw⟩ := ExGrid_smc_aux.exists_walk G t a' hc
    have hbl : (a' :: t).getLast (List.cons_ne_nil a' t) = b := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a' t)] at hb
      exact Option.some.inj hb
    let q := w.bypass
    have hsub : ∀ x ∈ q.support, x ∈ a' :: t := fun x hx =>
      hw x (SimpleGraph.Walk.support_bypass_subset_support w hx)
    have hpath : Menger.IsABPath G U S T q.support := by
      refine ⟨SimpleGraph.Walk.support_ne_nil q, (w.bypass_isPath).support_nodup,
        q.isChain_adj_support, fun v hv => hU v (hsub v hv), ⟨a', ?_, haS⟩, ⟨b, ?_, hbT⟩⟩
      · rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil q),
          SimpleGraph.Walk.head_support]
      · rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil q),
          SimpleGraph.Walk.getLast_support, hbl]
    obtain ⟨x, hxW, hxq⟩ := hW _ hpath
    exact ⟨x, hxW, hsub x hxq⟩
