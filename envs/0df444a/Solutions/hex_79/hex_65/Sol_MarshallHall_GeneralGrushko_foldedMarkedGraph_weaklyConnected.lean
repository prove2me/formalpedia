-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldedMarkedGraph_weaklyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:14.604069+00:00
-- url     : https://prove2.me/submissions/c9af8644-eefb-4311-8a6f-5b4b561ad62d

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep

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
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hM : M.WeaklyConnected) :
    @MarkedBinaryGraph.WeaklyConnected n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraph M e₀ ha q hq) := by
  intro v
  refine Quotient.inductionOn v ?_
  intro v
  obtain ⟨p⟩ := hM v
  exact ⟨foldSymmPath e₀ ha q hq p⟩
end MarshallHall.GeneralGrushko
