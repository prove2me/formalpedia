-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rerootMarkedGraph_isGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:32.225561+00:00
-- url     : https://prove2.me/submissions/147009ea-1d8f-41a5-a7cc-db97e1978b75

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Theorems.hex_e7.hex_83.Thm_MarshallHall_GeneralGrushko_rerootMarkedGraph_read

set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {r : V} (t : @Quiver.Path V qV M.base r)
    (ht : M.labeling.pathRead t = 1) (hgen : M.IsGenerating) :
    (rerootMarkedGraph M t).IsGenerating := by
  change Subgroup.closure (Set.range (rerootMarkedGraph M t).read) = ⊤
  rw [rerootMarkedGraph_read M t ht]
  exact hgen
end MarshallHall.GeneralGrushko
