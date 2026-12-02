-- Prove2me | solution 1 for GraphCoveringTheory.schreier_basis_fintype_proved
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:29.925153+00:00
-- url     : https://prove2.me/submissions/554b6442-ea2c-4283-b53e-cedb32b5d037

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
    [Nonempty α] (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (FreeGroupBasis
      (Fin (1 + H.index * (Fintype.card α - 1))) H) := by
  rcases schreier_basis_fintype α H with ⟨B⟩
  have hα : 0 < Fintype.card α := Fintype.card_pos_iff.mpr inferInstance
  have hm : H.index * (Fintype.card α - 1) =
      H.index * Fintype.card α - H.index := by
    rw [Nat.sub_one]
    exact Nat.mul_pred H.index (Fintype.card α)
  have hindex : H.index * Fintype.card α + 1 - H.index =
      1 + H.index * (Fintype.card α - 1) := by
    calc
      H.index * Fintype.card α + 1 - H.index =
          1 + H.index * Fintype.card α - H.index := by
        rw [Nat.add_comm (H.index * Fintype.card α) 1]
      _ = 1 + (H.index * Fintype.card α - H.index) :=
        Nat.add_sub_assoc (Nat.le_mul_of_pos_right H.index hα) 1
      _ = 1 + H.index * (Fintype.card α - 1) := by rw [← hm]
  rw [hindex] at B
  exact ⟨B⟩
end GraphCoveringTheory
