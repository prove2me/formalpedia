-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenMinimal_nielsenReduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:36.651447+00:00
-- url     : https://prove2.me/submissions/2b1c6a7a-e3bd-4098-b42e-628b94a1953c

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_e0.hex_9f.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_no_strict_mulRight_descent
import Theorems.hex_4a.hex_98.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_no_strict_mulRight_inv_descent
import Theorems.hex_9a.hex_11.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_no_strict_mulLeft_descent

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    {x : Fin n → G ∗ H} (hmin : NielsenMinimal x) :
    NielsenReduced x := by
  intro i j hij
  exact ⟨Nat.le_of_not_gt (nielsenMinimal_no_strict_mulRight_descent hmin i j hij),
    Nat.le_of_not_gt (nielsenMinimal_no_strict_mulRight_inv_descent hmin i j hij),
    Nat.le_of_not_gt (nielsenMinimal_no_strict_mulLeft_descent hmin i j hij)⟩
end MarshallHall.GeneralGrushko
