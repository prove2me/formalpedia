-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenMinimal_tupleFactorLength_le_mulLeft
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:15.458411+00:00
-- url     : https://prove2.me/submissions/0ac019bd-6c28-446e-a93a-7de77dedaa1b

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_d7.hex_64.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_mulLeft

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    {x : Fin n → G ∗ H} (hmin : NielsenMinimal x)
    (i j : Fin n) (hij : i ≠ j) :
    tupleFactorLength x ≤
      tupleFactorLength (Function.update x i (x j * x i)) := by
  exact hmin _ (nielsenEquivalent_mulLeft x i j hij)
end MarshallHall.GeneralGrushko
