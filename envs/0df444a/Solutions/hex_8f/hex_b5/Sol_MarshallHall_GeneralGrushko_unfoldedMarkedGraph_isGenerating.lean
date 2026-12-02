-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldedMarkedGraph_isGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:59.427473+00:00
-- url     : https://prove2.me/submissions/c01b9389-025e-4662-904a-ef186a8057d9

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_5f.hex_a6.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraph_read

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base) (hgen : M.IsGenerating) :
    (@MarkedBinaryGraph.IsGenerating n G H
      (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldedMarkedGraph M e₀ ha)) := by
  change Subgroup.closure (Set.range (@MarkedBinaryGraph.read n G H
    (UnfoldVertex (allArrowSource e₀)) _ _
    (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
    (unfoldedMarkedGraph M e₀ ha))) = ⊤
  have hread :
      @MarkedBinaryGraph.read n G H (UnfoldVertex (allArrowSource e₀)) _ _
        (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
        (unfoldedMarkedGraph M e₀ ha) = M.read := by
    funext i
    exact unfoldedMarkedGraph_read M e₀ ha i
  rw [hread]
  exact hgen
end MarshallHall.GeneralGrushko
