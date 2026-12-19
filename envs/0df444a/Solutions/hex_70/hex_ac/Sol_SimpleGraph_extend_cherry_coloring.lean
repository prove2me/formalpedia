-- Prove2me | solution 1 for SimpleGraph.extend_cherry_coloring
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:44.157027+00:00
-- url     : https://prove2.me/submissions/a89b628f-330f-4f60-94bc-95769f7e8181

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ k) {r x y : V} (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) :
    ∀ (M : List V) (S : Finset V), M.Nodup → HasLaterNeighbor G r M →
      (∀ v : V, v ∈ M ↔ v ∉ S) → ∀ (hxS : x ∈ S) (hyS : y ∈ S),
      (∃ C : (G.induce (S : Set V)).Coloring (Fin k), C ⟨x, hxS⟩ = C ⟨y, hyS⟩) →
      G.Colorable k := by
  classical
  intro M
  induction M with
  | nil =>
    intro S _ _ hpart _ _ ⟨C, _⟩
    have hS : ∀ v : V, v ∈ S := fun v ↦ by simpa using (hpart v).not_left
    exact ⟨Coloring.mk (fun v ↦ C ⟨v, hS v⟩) fun h ↦ C.valid h⟩
  | cons v tail ih =>
    intro S hnd hhl hpart hxS hyS ⟨C, hCxy⟩
    have hv_notS : v ∉ S := (hpart v).mp List.mem_cons_self
    let nbrS : Finset V := (G.neighborFinset v).filter (· ∈ S)
    let used : Finset (Fin k) := nbrS.attach.image fun u ↦ C ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
    have hused_lt : #used < k := by
      rcases hhl.1 with hvr | ⟨w, hw_tail, hvw⟩
      · have hx_nbr : x ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v x).mpr (hvr ▸ hrx), hxS⟩
        have hy_nbr : y ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v y).mpr (hvr ▸ hry), hyS⟩
        have hsub : used ⊆ (nbrS.erase y).attach.image fun u ↦
            C ⟨u.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.2)).2⟩ := by
          intro c hc
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hc
          by_cases huy : u = y
          · subst huy
            exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxy_ne, hx_nbr⟩⟩,
              Finset.mem_attach _ _, hCxy⟩
          · exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huy, hu⟩⟩,
              Finset.mem_attach _ _, rfl⟩
        calc #used ≤ #((nbrS.erase y).attach.image fun u ↦
                C ⟨u.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.2)).2⟩) :=
              Finset.card_le_card hsub
          _ ≤ #(nbrS.erase y).attach := Finset.card_image_le
          _ = #(nbrS.erase y) := Finset.card_attach
          _ = #nbrS - 1 := Finset.card_erase_of_mem hy_nbr
          _ ≤ G.degree v - 1 := Nat.sub_le_sub_right
              (by rw [← card_neighborFinset_eq_degree]
                  exact Finset.card_le_card (Finset.filter_subset _ _)) 1
          _ < k := by have := hdeg v; omega
      · have hw_notS : w ∉ S := (hpart w).mp (List.mem_cons_of_mem v hw_tail)
        have hss : nbrS ⊂ G.neighborFinset v := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦
            hw_notS (Finset.mem_filter.mp (heq.symm ▸ (mem_neighborFinset G v w).mpr hvw)).2⟩
        calc #used ≤ #nbrS.attach := Finset.card_image_le
          _ = #nbrS := Finset.card_attach
          _ < #(G.neighborFinset v) := Finset.card_lt_card hss
          _ = G.degree v := card_neighborFinset_eq_degree G v
          _ ≤ k := hdeg v
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (by simpa using hused_lt :
      #used < #(Finset.univ : Finset (Fin k)))
    have havoid : ∀ u (huS : u ∈ S), G.Adj v u → C ⟨u, huS⟩ ≠ c₀ := fun u huS hvu hEq ↦
      hc₀ (Finset.mem_image.mpr ⟨⟨u, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G v u).mpr hvu, huS⟩⟩, Finset.mem_attach _ _, hEq⟩)
    let S' : Finset V := insert v S
    let C' : (G.induce (S' : Set V)).Coloring (Fin k) :=
      Coloring.mk (fun u ↦ if h : u.1 = v then c₀ else
        C ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩) <| by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : G.Adj a b := hab
        by_cases hav : a = v <;> by_cases hbv : b = v
        · exact (hab'.ne (hav.trans hbv.symm)).elim
        · simp only [hav, hbv, ↓reduceDIte]
          exact (havoid b ((Finset.mem_insert.mp hb).resolve_left hbv) (hav ▸ hab')).symm
        · simp only [hav, hbv, ↓reduceDIte]
          exact havoid a ((Finset.mem_insert.mp ha).resolve_left hav) (hbv ▸ hab'.symm)
        · simp only [hav, hbv, ↓reduceDIte]; exact C.valid hab'
    have hC'xy : C' ⟨x, Finset.mem_insert_of_mem hxS⟩ = C' ⟨y, Finset.mem_insert_of_mem hyS⟩ := by
      have hxv : x ≠ v := fun h ↦ hv_notS (h ▸ hxS)
      have hyv : y ≠ v := fun h ↦ hv_notS (h ▸ hyS)
      change (if h : x = v then c₀ else C ⟨x, _⟩) = (if h : y = v then c₀ else C ⟨y, _⟩)
      simp only [hxv, hyv, ↓reduceDIte]; exact hCxy
    refine ih S' (List.nodup_cons.mp hnd).2 hhl.2 (fun u ↦ ?_)
      (Finset.mem_insert_of_mem hxS) (Finset.mem_insert_of_mem hyS) ⟨C', hC'xy⟩
    have := hpart u
    have hv_nt : v ∉ tail := (List.nodup_cons.mp hnd).1
    simp only [S', Finset.mem_insert, List.mem_cons, not_or] at this ⊢
    exact ⟨fun hu ↦ ⟨fun h ↦ hv_nt (h ▸ hu), this.mp (Or.inr hu)⟩,
      fun ⟨hne, huS⟩ ↦ (this.mpr huS).resolve_left hne⟩
