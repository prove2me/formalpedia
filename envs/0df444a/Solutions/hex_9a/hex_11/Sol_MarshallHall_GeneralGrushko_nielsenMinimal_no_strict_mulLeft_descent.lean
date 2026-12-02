-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenMinimal_no_strict_mulLeft_descent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:14:59.985592+00:00
-- url     : https://prove2.me/submissions/add54ce3-365e-4e31-a1a4-4fabf4edd5db

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_5b.hex_db.Thm_MarshallHall_GeneralGrushko_tupleFactorLength_update_lt
import Theorems.hex_89.hex_c5.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_tupleFactorLength_le_mulLeft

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
    ¬ factorWordLength (x j * x i) < factorWordLength (x i) := by
  intro hlt
  have hstep := nielsenMinimal_tupleFactorLength_le_mulLeft hmin i j hij
  have hdesc := tupleFactorLength_update_lt x i (x j * x i) hlt
  exact (Nat.not_lt_of_ge hstep) hdesc
end MarshallHall.GeneralGrushko
