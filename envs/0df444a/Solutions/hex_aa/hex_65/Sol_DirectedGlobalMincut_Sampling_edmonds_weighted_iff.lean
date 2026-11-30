-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.edmonds_weighted_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:20.533614+00:00
-- url     : https://prove2.me/submissions/63ffcd99-fd06-49a2-b38e-46658edc24bb

import Mathlib
import Theorems.hex_5a.hex_6e.Thm_DirectedGlobalMincut_Sampling_edmonds_weighted_packing

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EWI

variable {n m : ℕ}

lemma tree_reach (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at this; exact this

lemma tree_subset (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T ⊆ G.arcs := by
  obtain ⟨A, _, _, hA⟩ := hT; rw [← hA]; exact A.arcs_subset

lemma tree_enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (tree_reach G r T hT v) hv
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨tree_subset G r T hT ha, h1, h2⟩

end EWI

open EWI in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ) :
    (∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ e, (Finset.univ.filter (fun s => e ∈ A s)).card ≤ w e) ↔
    ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e := by
  constructor
  · rintro ⟨A, hA, hmult⟩ S hS
    calc k = ∑ _s : Fin k, 1 := by simp
      _ ≤ ∑ s : Fin k, (A s ∩ G.enteringArcs S).card :=
          Finset.sum_le_sum (fun s _ => tree_enters G r (A s) (hA s) S hS)
      _ = ∑ s : Fin k, ∑ e ∈ G.enteringArcs S, if e ∈ A s then 1 else 0 := by
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e; simp [and_comm]
      _ = ∑ e ∈ G.enteringArcs S, (Finset.univ.filter (fun s => e ∈ A s)).card := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
          rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ e ∈ G.enteringArcs S, w e := Finset.sum_le_sum (fun e _ => hmult e)
  · intro h
    exact edmonds_weighted_packing G r w k h
