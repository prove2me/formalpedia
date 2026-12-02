-- Prove2me | solution 1 for GraphCoveringTheory.freeGroupoidGeneratorSet_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:04:17.085866+00:00
-- url     : https://prove2.me/submissions/cca78b5b-4eaf-48a9-a0db-949828b7caca

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_e4.hex_01.Thm_FiniteGraphFreeGroup_symmetrified_tree_set_card


set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (G : Type u) [Groupoid G]
    [IsFreeGroupoid G] [IsConnected G]
    [Fintype (IsFreeGroupoid.Generators G)]
    [∀ a b : IsFreeGroupoid.Generators G, Fintype (a ⟶ b)] (r : G) :
    Fintype.card (freeGroupoidGeneratorSet G r) =
      Fintype.card (Quiver.Total (IsFreeGroupoid.Generators G)) + 1 -
        Fintype.card (IsFreeGroupoid.Generators G) := by
  classical
  let G' := IsFreeGroupoid.Generators G
  letI : RootedConnected (show Symmetrify G' from r) :=
    @IsFreeGroupoid.generators_connected G _ _ _ r
  let T := freeGroupoidTree G r
  letI : Arborescence T := freeGroupoidTree_arborescence G r
  let S : Set (Quiver.Total G') :=
    wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)
  letI : Fintype S := FiniteGraphFreeGroup.setSubtypeFintype S
  letI : Fintype (Sᶜ : Set (Quiver.Total G')) :=
    FiniteGraphFreeGroup.setSubtypeFintype Sᶜ
  have hS : Fintype.card S = Fintype.card G' - 1 := by
    simpa [S, T] using (FiniteGraphFreeGroup.symmetrified_tree_set_card T)
  have hcomp : Fintype.card (Sᶜ : Set (Quiver.Total G')) =
      Fintype.card (Quiver.Total G') - Fintype.card S := by
    exact @Fintype.card_subtype_compl _ _ (fun e : Quiver.Total G' => e ∈ S)
      (FiniteGraphFreeGroup.setSubtypeFintype S)
      (FiniteGraphFreeGroup.setSubtypeFintype Sᶜ)
  have htreele : Fintype.card S ≤ Fintype.card (Quiver.Total G') :=
    Fintype.card_subtype_le _
  have htreele' : Fintype.card G' - 1 ≤ Fintype.card (Quiver.Total G') := by
    rw [← hS]
    exact htreele
  have hGpos : 1 ≤ Fintype.card G' := Fintype.card_pos_iff.mpr ⟨r⟩
  change Fintype.card (Sᶜ : Set (Quiver.Total G')) =
    Fintype.card (Quiver.Total G') + 1 - Fintype.card G'
  rw [hcomp, hS]
  omega
end GraphCoveringTheory
