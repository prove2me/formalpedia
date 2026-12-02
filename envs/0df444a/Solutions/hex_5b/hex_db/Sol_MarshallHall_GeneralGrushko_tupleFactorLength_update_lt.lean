-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.tupleFactorLength_update_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:06.302815+00:00
-- url     : https://prove2.me/submissions/b08cd48d-a391-4898-9704-4564af89eb1b

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_a2.hex_72.Thm_MarshallHall_GeneralGrushko_tupleFactorLength_update
import Theorems.hex_00.hex_f1.Thm_MarshallHall_GeneralGrushko_tupleFactorLength_split

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (x : Fin n → G ∗ H)
    (i : Fin n) (a : G ∗ H)
    (ha : factorWordLength a < factorWordLength (x i)) :
    tupleFactorLength (Function.update x i a) < tupleFactorLength x := by
  rw [tupleFactorLength_update, tupleFactorLength_split]
  exact Nat.add_lt_add_right ha _
end MarshallHall.GeneralGrushko
