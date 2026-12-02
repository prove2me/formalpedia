-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenMinimal_no_strict_mulRight_inv_descent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:47.160899+00:00
-- url     : https://prove2.me/submissions/8c7d5083-bade-46a3-8b50-9aeece899140

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_5b.hex_db.Thm_MarshallHall_GeneralGrushko_tupleFactorLength_update_lt
import Theorems.hex_a4.hex_15.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_tupleFactorLength_le_mulRight_inv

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
    ¬ factorWordLength (x i * (x j)⁻¹) < factorWordLength (x i) := by
  intro hlt
  have hstep := nielsenMinimal_tupleFactorLength_le_mulRight_inv hmin i j hij
  have hdesc := tupleFactorLength_update_lt x i (x i * (x j)⁻¹) hlt
  exact (Nat.not_lt_of_ge hstep) hdesc
end MarshallHall.GeneralGrushko
