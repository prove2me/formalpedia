-- Prove2me | solution 1 for NRR.PrimeSymmetry.coordinate_fixed_iff_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:37:34.852876+00:00
-- url     : https://prove2.me/submissions/b8f566ff-aa40-43b1-bfb1-bb9deca37b15

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Theorems.hex_6c.hex_07.Thm_NRR_PrimeSymmetry_coordinate_fixed_constant
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open NRR
variable {p : ℕ}
namespace NRR
namespace PrimeSymmetry
theorem _root_.solution
    (hp : Nat.Prime p) (v : Fin p → ℝ) :
    (∀ g : PrimeSymmetry hp, g • v = v) ↔
      ∃ c : ℝ, v = fun _ => c := by
  constructor
  · intro h
    let i0 : Fin p := ⟨0, hp.pos⟩
    refine ⟨v i0, ?_⟩
    funext i
    exact PrimeSymmetry.coordinate_fixed_constant hp v h i i0
  · rintro ⟨c, rfl⟩ g
    funext i
    rfl
end PrimeSymmetry
end NRR
