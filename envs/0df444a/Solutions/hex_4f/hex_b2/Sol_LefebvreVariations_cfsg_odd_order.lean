-- Prove2me | solution 1 for LefebvreVariations.cfsg_odd_order
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:56:23.431859+00:00
-- url     : https://prove2.me/submissions/92730274-667e-4481-b1c5-90753dc6398a

import Mathlib
import Theorems.hex_b0.hex_13.Thm_CayleyErdosGyarfas_feit_thompson

universe u

theorem solution (G : Type u) [Group G] [Finite G] [IsSimpleGroup G]
    (hodd : Odd (Nat.card G)) :
    ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p)) := by
  have hsol : Group.IsSolvable G := CayleyErdosGyarfas.feit_thompson hodd
  have hcomm : ∀ a b : G, a * b = b * a := IsSimpleGroup.comm_iff_isSolvable.mpr hsol
  let inst : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  have hp : (Nat.card G).Prime := @IsSimpleGroup.prime_card G inst _
  obtain ⟨p, hpe⟩ : ∃ p : ℕ, Nat.card G = p := ⟨_, rfl⟩
  rw [hpe] at hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ⟨mulEquivOfPrimeCardEq hpe ?_⟩⟩
  rw [Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod p
