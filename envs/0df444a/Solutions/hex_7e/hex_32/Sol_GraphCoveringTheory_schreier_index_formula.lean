-- Prove2me | solution 1 for GraphCoveringTheory.schreier_index_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:41.927478+00:00
-- url     : https://prove2.me/submissions/a6b41008-cfc2-43d5-a9a8-dae5db377d63

import Definitions.hex_e8.hex_ee.Def_GraphCoveringTheory
import Definitions.hex_d9.hex_99.Def_GraphCoveringTheory_Solution
import Theorems.hex_a8.hex_5d.Thm_GraphCoveringTheory_schreier_index_formula_fintype_proved


set_option autoImplicit true
open FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (α : Type u) [Fintype α] [Nonempty α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (H ≃* FreeGroup (Fin (1 + H.index * (Fintype.card α - 1)))) := by
  exact schreier_index_formula_fintype_proved α H
end GraphCoveringTheory
