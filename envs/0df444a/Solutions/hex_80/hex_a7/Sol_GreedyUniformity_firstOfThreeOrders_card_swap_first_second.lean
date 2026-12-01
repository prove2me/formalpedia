-- Prove2me | solution 1 for GreedyUniformity.firstOfThreeOrders_card_swap_first_second
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:55:55.370531+00:00
-- url     : https://prove2.me/submissions/278b401a-468d-44fb-944b-13c0c53e37bf

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_90.hex_a2.Thm_GreedyUniformity_idxOf_map_equiv
public import Theorems.hex_79.hex_39.Thm_GreedyUniformity_map_equiv_isVertexOrder
public import Theorems.hex_74.hex_52.Thm_GreedyUniformity_mem_firstOfThreeOrders_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (firstOfThreeOrders a b c).card =
      (firstOfThreeOrders b a c).card := by
  classical
  let σ : Equiv.Perm V := Equiv.swap a b
  apply Finset.card_bij (fun l _ => l.map σ)
  · intro l hl
    have h := (mem_firstOfThreeOrders_iff).1 hl
    apply (mem_firstOfThreeOrders_iff).2
    refine ⟨map_equiv_isVertexOrder σ h.1, ?_, ?_⟩
    · have hbpos : (l.map σ).idxOf b = l.idxOf a := by
        simpa [σ] using idxOf_map_equiv σ l a
      have hapos : (l.map σ).idxOf a = l.idxOf b := by
        simpa [σ] using idxOf_map_equiv σ l b
      simpa [hbpos, hapos] using h.2.1
    · have hbpos : (l.map σ).idxOf b = l.idxOf a := by
        simpa [σ] using idxOf_map_equiv σ l a
      have hcpos : (l.map σ).idxOf c = l.idxOf c := by
        have hs : σ c = c := by
          exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
        simpa [hs] using idxOf_map_equiv σ l c
      simpa [hbpos, hcpos] using h.2.2
  · intro l hl m hm heq
    exact (List.map_injective_iff.mpr σ.injective) heq
  · intro m hm
    refine ⟨m.map σ, ?_, ?_⟩
    · have h := (mem_firstOfThreeOrders_iff).1 hm
      apply (mem_firstOfThreeOrders_iff).2
      refine ⟨map_equiv_isVertexOrder σ h.1, ?_, ?_⟩
      · have hapos : (m.map σ).idxOf a = m.idxOf b := by
          simpa [σ] using idxOf_map_equiv σ m b
        have hbpos : (m.map σ).idxOf b = m.idxOf a := by
          simpa [σ] using idxOf_map_equiv σ m a
        simpa [hapos, hbpos] using h.2.1
      · have hapos : (m.map σ).idxOf a = m.idxOf b := by
          simpa [σ] using idxOf_map_equiv σ m b
        have hcpos : (m.map σ).idxOf c = m.idxOf c := by
          have hs : σ c = c := by
            exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
          simpa [hs] using idxOf_map_equiv σ m c
        simpa [hapos, hcpos] using h.2.2
    · simpa [List.map_map, Function.comp_def, σ] using (rfl : m = m)
end GreedyUniformity
