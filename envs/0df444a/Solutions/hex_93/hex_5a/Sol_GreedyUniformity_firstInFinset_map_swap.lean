-- Prove2me | solution 1 for GreedyUniformity.firstInFinset_map_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:59:45.564918+00:00
-- url     : https://prove2.me/submissions/ef67a158-154e-493b-b969-ccb4007711b9

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_ba.hex_46.Thm_GreedyUniformity_precedes_map_equiv_iff_firstIn
public import Theorems.hex_32.hex_01.Thm_GreedyUniformity_firstInFinset_eq_iff
public import Theorems.hex_12.hex_d9.Thm_GreedyUniformity_swap_mem_iff_of_mem
public import Theorems.hex_79.hex_39.Thm_GreedyUniformity_map_equiv_isVertexOrder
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
    {R : Finset V} (hR : R.Nonempty)
    {a b : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    {order : List V} (horder : IsVertexOrder order)
    (hfirst : firstInFinset R hR order = a) :
    firstInFinset R hR (order.map (Equiv.swap a b)) = b := by
  let σ : Equiv.Perm V := Equiv.swap a b
  apply (firstInFinset_eq_iff R hR
    (map_equiv_isVertexOrder σ horder) b).2
  refine ⟨hb, ?_⟩
  intro z hz hzb
  let y : V := σ.symm z
  have hyz : σ y = z := σ.apply_symm_apply z
  have hyR : y ∈ R := by
    apply (swap_mem_iff_of_mem ha hb).1
    simpa [σ, hyz] using hz
  have hya : y ≠ a := by
    intro hya
    apply hzb
    rw [← hyz, hya]
    simp [σ]
  have hsource :=
    ((firstInFinset_eq_iff R hR horder a).1 hfirst).2 y hyR hya
  have hmapped :
      Precedes (order.map σ) (σ a) (σ y) :=
    (precedes_map_equiv_iff_firstIn σ order a y).2 hsource
  simpa [σ, hyz] using hmapped
end GreedyUniformity
