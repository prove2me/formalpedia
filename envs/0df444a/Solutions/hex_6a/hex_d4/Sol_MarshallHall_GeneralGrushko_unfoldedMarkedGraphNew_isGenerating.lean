-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldedMarkedGraphNew_isGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:18.450079+00:00
-- url     : https://prove2.me/submissions/c3e7786e-53f9-4b16-ad47-87928543ec14

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_da.hex_90.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraphNew_read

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
      (unfoldedMarkedGraphNew M e₀ ha)) := by
  change Subgroup.closure (Set.range (@MarkedBinaryGraph.read n G H
    (UnfoldVertex (allArrowSource e₀)) _ _
    (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
    (unfoldedMarkedGraphNew M e₀ ha))) = ⊤
  have hread :
      @MarkedBinaryGraph.read n G H (UnfoldVertex (allArrowSource e₀)) _ _
        (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
        (unfoldedMarkedGraphNew M e₀ ha) = M.read := by
    funext i
    exact unfoldedMarkedGraphNew_read M e₀ ha i
  rw [hread]
  exact hgen
end MarshallHall.GeneralGrushko
