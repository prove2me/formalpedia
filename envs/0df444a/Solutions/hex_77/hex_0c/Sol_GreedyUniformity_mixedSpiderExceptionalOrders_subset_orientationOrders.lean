-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderExceptionalOrders_subset_orientationOrders
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:14:31.774807+00:00
-- url     : https://prove2.me/submissions/e8df1394-567b-4d4d-821a-ea621269c1e2

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Theorems.hex_d9.hex_4c.Thm_GreedyUniformity_mem_mixedSpiderExceptionalOrders_iff
public import Theorems.hex_b9.hex_81.Thm_GreedyUniformity_mem_mixedSpiderOrientationOrders_iff


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) :
    mixedSpiderExceptionalOrders (l := l) S ⊆
      mixedSpiderOrientationOrders (l := l) S := by
  intro order h
  rcases (mem_mixedSpiderExceptionalOrders_iff).1 h with
    ⟨horder, hfirst, hpat⟩
  exact (mem_mixedSpiderOrientationOrders_iff).2 ⟨horder, hpat⟩
end GreedyUniformity
