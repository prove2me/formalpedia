-- Prove2me | solution 1 for TunnellN41.fibre_residual_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:49:04.879995+00:00
-- url     : https://prove2.me/submissions/1f6f54c7-3f80-4196-8971-425671afde6e

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_7d.hex_26.Thm_TunnellN41_tunnellMap41_apply
import Theorems.hex_55.hex_7e.Thm_TunnellMap_Examples41_tunnellMapTotal41_fibre_residual


set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution (p : BRep 41) :
    tunnellMap41 p = targetResidual ↔
      p = sourceResidualEven ∨ p = sourceResidualOdd := by
  rw [tunnellMap41_apply, Equiv.symm_apply_eq]
  rw [show aEquiv 41 targetResidual = TunnellMap.Examples41.targetResidual41 from rfl]
  rw [TunnellMap.Examples41.tunnellMapTotal41_fibre_residual (bEquiv 41 p)]
  constructor
  · rintro (h | h)
    · exact Or.inl ((bEquiv 41).injective h)
    · exact Or.inr ((bEquiv 41).injective h)
  · rintro (h | h)
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
end TunnellN41
