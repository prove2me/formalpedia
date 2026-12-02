-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldedMarkedGraphSymm_isGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:15.000095+00:00
-- url     : https://prove2.me/submissions/78c4d555-b738-4509-ab81-113204d6208e

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_cb.hex_87.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraphSymm_read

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
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hread : M.labeling.symmPathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹)
    (hM : M.IsGenerating) :
    (@MarkedBinaryGraph.IsGenerating n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraphSymm M e₀ ha q hq)) := by
  change Subgroup.closure (Set.range (@MarkedBinaryGraph.read n G H
    (foldVertex a b) _ _ (foldQuiver e₀) (foldHasReverse e₀)
    (foldedMarkedGraphSymm M e₀ ha q hq))) = ⊤
  rw [foldedMarkedGraphSymm_read M e₀ ha q hq hread]
  exact hM
end MarshallHall.GeneralGrushko
