-- Prove2me | solution 1 for GraphCoveringTheory.schreier_index_formula_fintype_proved
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:05.108313+00:00
-- url     : https://prove2.me/submissions/a19ced96-f6b2-48fd-b043-84ef9efcd441

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_9c.hex_00.Thm_GraphCoveringTheory_schreier_basis_fintype_proved

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (α : Type u) [Fintype α]
    [Nonempty α] (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (H ≃* FreeGroup (Fin
      (1 + H.index * (Fintype.card α - 1)))) := by
  rcases schreier_basis_fintype_proved α H with ⟨B⟩
  exact ⟨B.repr⟩
end GraphCoveringTheory
