-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.roseMarkedGraph_weaklyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:50.493728+00:00
-- url     : https://prove2.me/submissions/e9f1714e-8b6a-4ee6-8d7b-873e78f492f6

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (w : Fin n → List (Sum G H)) :
    (roseMarkedGraph w).WeaklyConnected := by
  intro v
  cases v with
  | none =>
      exact ⟨Path.nil⟩
  | some q =>
      let i : Fin n := q.1
      let k : Fin ((w i).length - 1) := q.2
      have hp :
          @Quiver.Path (RoseVertex w) (roseQuiver w)
            none (rosePosition w i ⟨k.val + 1, by omega⟩) :=
        roseForwardPathAux w i (k.val + 1) (by omega)
      have htarget :
          rosePosition w i ⟨k.val + 1, by omega⟩ = some ⟨i, k⟩ :=
        rosePosition_interior w i k
      refine ⟨((Symmetrify.of (V := RoseVertex w)).mapPath hp).cast rfl htarget⟩
end MarshallHall.GeneralGrushko
