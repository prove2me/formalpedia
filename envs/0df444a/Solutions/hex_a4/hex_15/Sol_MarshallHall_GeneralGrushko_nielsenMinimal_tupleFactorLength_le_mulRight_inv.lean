-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenMinimal_tupleFactorLength_le_mulRight_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:11.712408+00:00
-- url     : https://prove2.me/submissions/ee14375a-af48-42a9-943b-47268d25cea8

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_75.hex_54.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_mulRight_inv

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
      tupleFactorLength (Function.update x i (x i * (x j)⁻¹)) := by
  apply hmin
  exact nielsenEquivalent_mulRight_inv x i j hij
end MarshallHall.GeneralGrushko
