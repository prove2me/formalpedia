-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_crosses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:52:31.18603+00:00
-- url     : https://prove2.me/submissions/91f78a98-765d-4bf9-8008-0e156344ecad

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace AC

variable {n m : ℕ}

lemma enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  obtain ⟨⟨v, hv⟩, hrS⟩ := hS
  have hreach := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at hreach
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hrS
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  exact key v hreach hv

theorem ac (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨a, ha, h1, h2⟩ := enters G r T hT S hS
  have haA : a ∈ G.arcs := by
    obtain ⟨A, _, _, hA⟩ := hT
    exact A.arcs_subset (by rw [hA]; exact ha)
  apply Finset.card_pos.mpr
  exact ⟨a, Finset.mem_inter.mpr ⟨ha, by simp [Digraph.enteringArcs, haA, h1, h2]⟩⟩

end AC

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    1 ≤ (T ∩ G.enteringArcs S).card :=
  AC.ac G r T hT S hS
