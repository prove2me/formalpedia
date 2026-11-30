-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respecting_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:25:27.501504+00:00
-- url     : https://prove2.me/submissions/028db741-8f47-4d87-bdde-dd24b0924217

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hS : IsRootedCut r S) (e : Fin m)
    (he : T ∩ G.enteringArcs S = {e}) :
    G.head e ∈ S ∧
    (∀ x ∈ S, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y)
      (G.head e) x) ∧
    (∀ a ∈ T, a ≠ e → G.head a ∈ S → G.tail a ∈ S) := by
  have hmem : e ∈ T ∩ G.enteringArcs S := by rw [he]; exact Finset.mem_singleton_self e
  rw [Finset.mem_inter] at hmem
  have heS : G.head e ∈ S := by
    have := hmem.2; simp only [Digraph.enteringArcs, Finset.mem_filter] at this; exact this.2.2
  obtain ⟨A, hV, hr, hA⟩ := hT
  have harcs : ∀ a ∈ T, a ∈ G.arcs := fun a ha => A.arcs_subset (by rw [hA]; exact ha)
  have only : ∀ a ∈ T, G.tail a ∉ S → G.head a ∈ S → a = e := by
    intro a ha h1 h2
    have : a ∈ T ∩ G.enteringArcs S := by
      rw [Finset.mem_inter]
      exact ⟨ha, by simp [Digraph.enteringArcs, harcs a ha, h1, h2]⟩
    rw [he] at this
    exact Finset.mem_singleton.mp this
  refine ⟨heS, ?_, ?_⟩
  · intro x hx
    have hreach := A.reach x (by rw [hV]; exact Finset.mem_univ _)
    rw [hr, hA] at hreach
    have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
        x ∈ S → Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y)
          (G.head e) x := by
      intro x hx
      induction hx with
      | refl => intro h; exact absurd h hS.2
      | @tail y z _ hyz ih =>
        intro hz
        obtain ⟨a, ha, h1, h2⟩ := hyz
        by_cases hy : y ∈ S
        · exact Relation.ReflTransGen.tail (ih hy) ⟨a, ha, h1, h2⟩
        · have := only a ha (h1 ▸ hy) (h2 ▸ hz)
          subst this
          rw [← h2]
    exact key x hreach hx
  · intro a ha hne h2
    by_contra h1
    exact hne (only a ha h1 h2)
