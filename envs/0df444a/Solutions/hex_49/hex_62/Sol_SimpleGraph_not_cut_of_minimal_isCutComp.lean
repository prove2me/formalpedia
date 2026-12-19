-- Prove2me | solution 1 for SimpleGraph.not_cut_of_minimal_isCutComp
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:43:19.937018+00:00
-- url     : https://prove2.me/submissions/1252de2e-4914-4d99-b052-bacec398bc8f

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_fc.hex_96.Thm_SimpleGraph_exists_isCutComp_of_not_connected

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Finite V] {H : SimpleGraph V}
    (hHconn : H.Connected) {R : Finset V} {c : V} {S : Finset V}
    (hS : IsCutComp H c S) (hSR : S ⊆ R)
    (hmin : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S ≤ #S')
    {x : V} (hxS : x ∈ S) : (H.induce ({x}ᶜ : Set V)).Connected := by
  have : Fintype V := Fintype.ofFinite V
  classical
  by_contra hnc
  have hcx : c ≠ x := fun h ↦ hS.notMem (h ▸ hxS)
  have hcompl_reach : ∀ (z : V) (hzS : z ∉ S),
      (H.induce ({x}ᶜ : Set V)).Reachable ⟨z, fun h ↦ hzS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
    intro z hzS
    obtain ⟨p⟩ := hHconn z c
    have haux : ∀ {a b : V}, H.Walk a b → ∀ (haS : a ∉ S), b = c →
        (H.induce ({x}ᶜ : Set V)).Reachable ⟨a, fun h ↦ haS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
      intro a b q
      induction q with
      | nil => intro _ rfl; exact Reachable.refl _
      | @cons u v w huv r ih =>
        intro huS hw
        by_cases hvS : v ∈ S
        · rcases hS.boundary v hvS u huv.symm with rfl | hu'
          · exact Reachable.refl _
          · exact (huS hu').elim
        · have hadjx : (H.induce ({x}ᶜ : Set V)).Adj
              ⟨u, fun h ↦ huS (h ▸ hxS)⟩ ⟨v, fun h ↦ hvS (h ▸ hxS)⟩ := huv
          exact Reachable.trans (Adj.reachable hadjx) (ih hvS hw)
    exact haux p hzS rfl
  obtain ⟨y, hyx, hy_not_reach⟩ : ∃ y : V, ∃ hyx : y ≠ x,
      ¬ (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨c, hcx⟩ := by
    by_contra hall; push Not at hall
    have : Nonempty ({x}ᶜ : Set V) := ⟨⟨c, hcx⟩⟩
    exact hnc (Connected.mk fun a b ↦ (hall a.1 a.2).trans (hall b.1 b.2).symm)
  obtain ⟨S', hyS', hS'⟩ := exists_isCutComp_of_not_connected hyx hnc
  have hS'_sub : S' ⊆ S.erase x := by
    intro u huS'
    have hux : u ≠ x := fun h ↦ hS'.notMem (h ▸ huS')
    refine Finset.mem_erase.mpr ⟨hux, ?_⟩
    by_contra huS
    obtain ⟨p⟩ := hS'.connected ⟨y, hyS'⟩ ⟨u, huS'⟩
    let hmap : H.induce (S' : Set V) →g H.induce ({x}ᶜ : Set V) :=
      { toFun := fun a ↦ ⟨a.1, fun h ↦ hS'.notMem (h ▸ a.2)⟩, map_rel' := id }
    have hyu : (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨u, hux⟩ :=
      ⟨(p.map hmap).copy rfl rfl⟩
    exact hy_not_reach (hyu.trans (hcompl_reach u huS))
  have hlt : #S' < #S := (Finset.card_le_card hS'_sub).trans_lt (Finset.card_erase_lt_of_mem hxS)
  have hge := hmin x S' hS' (hS'_sub.trans ((Finset.erase_subset x S).trans hSR))
  omega
