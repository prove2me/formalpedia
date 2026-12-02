-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.allArrowLabels_closure_eq_top_of_markedGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:58.018515+00:00
-- url     : https://prove2.me/submissions/743af40e-67d8-4583-ab4e-6ecf64f31bdc

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_3c.hex_7b.Thm_MarshallHall_GeneralGrushko_pathRead_mem_closure_allArrowLabels

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hgen : M.IsGenerating) :
    Subgroup.closure (Set.range (fun e : AllArrow (V := V) =>
      separatedMap (allArrowLabel M.labeling e))) = ⊤ := by
  apply top_unique
  intro x hx
  have hx' : x ∈ Subgroup.closure (Set.range M.read) := by
    rw [hgen]
    trivial
  have hle : Subgroup.closure (Set.range M.read) ≤
      Subgroup.closure (Set.range (fun e : AllArrow (V := V) =>
        separatedMap (allArrowLabel M.labeling e))) := by
    apply (Subgroup.closure_le _).mpr
    rintro y ⟨i, rfl⟩
    change M.labeling.pathRead (M.loops i) ∈ _
    exact pathRead_mem_closure_allArrowLabels M.labeling (M.loops i)
  exact hle hx'
end MarshallHall.GeneralGrushko
