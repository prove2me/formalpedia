-- Prove2me | solution 1 for GraphCoveringTheory.schreier_index_formula_fintype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:19.261515+00:00
-- url     : https://prove2.me/submissions/3d35cd2f-db07-4ab4-b7b7-42df6b21d914

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_ee.hex_d3.Thm_GraphCoveringTheory_schreier_basis_fintype

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (α : Type u) [Fintype α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (H ≃* FreeGroup (Fin
      (H.index * Fintype.card α + 1 - H.index))) := by
  rcases schreier_basis_fintype α H with ⟨B⟩
  exact ⟨B.repr⟩
end GraphCoveringTheory
