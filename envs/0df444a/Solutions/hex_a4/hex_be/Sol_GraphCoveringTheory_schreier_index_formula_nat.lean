-- Prove2me | solution 1 for GraphCoveringTheory.schreier_index_formula_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:05.658173+00:00
-- url     : https://prove2.me/submissions/56daedb2-6b53-48eb-9e6c-16263234ad00

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_55.hex_56.Thm_GraphCoveringTheory_schreier_index_formula_fintype

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (n : ℕ) (H : Subgroup (FreeGroup (Fin n)))
    [H.FiniteIndex] :
    Nonempty (H ≃* FreeGroup (Fin (H.index * n + 1 - H.index))) := by
  letI : Fintype (Fin n) := Fin.fintype n
  have h := schreier_index_formula_fintype (Fin n) H
  rw [Fintype.card_fin] at h
  exact h
end GraphCoveringTheory
