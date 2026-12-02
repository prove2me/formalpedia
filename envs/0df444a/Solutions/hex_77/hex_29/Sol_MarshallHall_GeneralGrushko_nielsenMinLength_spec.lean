-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenMinLength_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:29.190031+00:00
-- url     : https://prove2.me/submissions/7a1c3373-8794-462a-ae5a-fb264d38c6ad

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (x : Fin n → G ∗ H) :
    NielsenLengthRepresented x (nielsenMinLength x) := by
  classical
  exact Nat.find_spec (show ∃ k, NielsenLengthRepresented x k from
    ⟨tupleFactorLength x, x, Relation.ReflTransGen.refl, rfl⟩)
end MarshallHall.GeneralGrushko
