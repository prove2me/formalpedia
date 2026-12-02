-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldedMarkedGraphNew_weaklyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:28:24.976288+00:00
-- url     : https://prove2.me/submissions/bc215dd8-de69-4bfa-8b2d-ccd4aeb9936c

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_5c.hex_89.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraph_weaklyConnected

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
    (ha : allArrowSource e₀ = M.base)
    (hconn : M.WeaklyConnected) :
    (@MarkedBinaryGraph.WeaklyConnected n G H
      (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldedMarkedGraphNew M e₀ ha)) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  intro z
  obtain ⟨p⟩ := unfoldedMarkedGraph_weaklyConnected M e₀ ha hconn z
  refine ⟨?_⟩
  exact (@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver M.labeling e₀)).mapPath
      (unfoldSwitchNewOld M.labeling e₀) |>.comp p
end MarshallHall.GeneralGrushko
