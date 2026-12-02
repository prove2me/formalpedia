-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.reducedTupleRose_isGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:20.632941+00:00
-- url     : https://prove2.me/submissions/e049e1c7-dc7f-4978-b337-1e1bca9c4376

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Theorems.hex_48.hex_f3.Thm_MarshallHall_GeneralGrushko_reducedTupleRose_read

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (x : Fin n → G ∗ H)
    (hx : Subgroup.closure (Set.range x) = ⊤) :
    (reducedTupleRose x).IsGenerating := by
  change Subgroup.closure (Set.range (reducedTupleRose x).read) = ⊤
  rw [reducedTupleRose_read]
  exact hx
end MarshallHall.GeneralGrushko
