-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.terminal_euler_gives_separated_generators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:49.920962+00:00
-- url     : https://prove2.me/submissions/5352bedb-0576-4e7a-a2c5-04db0e4828b8

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Theorems.hex_2f.hex_f3.Thm_MarshallHall_GeneralGrushko_exists_separated_generators_of_euler_bound


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {V : Type u} [Fintype V]
    [qV : Quiver V] [hV : HasInvolutiveReverse V]
    [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1))
    (hone : Fintype.card V = 1) :
    ∃ s : Fin n → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by
  exact exists_separated_generators_of_euler_bound M hfree hgen hone hEuler
end MarshallHall.GeneralGrushko
