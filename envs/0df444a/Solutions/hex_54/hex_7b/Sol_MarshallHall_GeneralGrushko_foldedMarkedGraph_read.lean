-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldedMarkedGraph_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:54.699456+00:00
-- url     : https://prove2.me/submissions/5333e8aa-0775-4299-8a88-3bb9c37bfd7b

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_cb.hex_97.Thm_MarshallHall_GeneralGrushko_foldMapPath_read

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
    (hread : M.labeling.pathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹) :
    (@MarkedBinaryGraph.read n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraph M e₀ ha q hq)) = M.read := by
  funext i
  change (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling M.labeling e₀) _ _
      (foldMapPath e₀ ha q hq (M.loops i))) =
    M.labeling.pathRead (M.loops i)
  exact foldMapPath_read M.labeling e₀ ha q hq hread (M.loops i)
end MarshallHall.GeneralGrushko
