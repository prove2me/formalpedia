-- Prove2me | solution 1 for UpperTheory.V.Stk.single_inv_mul_groupRingSumOverUnitsInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:27:54.224059+00:00
-- url     : https://prove2.me/submissions/93575290-362b-4a9c-9a80-f0a50242b9bc

import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_d5.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SingleInvMulGroupRingSumOverUnitsInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.Stk
namespace UpperTheory.V.Stk
theorem _root_.solution :
    ∀ (M a : ℕ) [NeZero M] (ha : a.Coprime M) (R Γ : Type) [CommRing R] [Group Γ] (φ : (ZMod M)ˣ →* Γ) (c : R)
      (f : ZMod M → R),
      MonoidAlgebra.single (φ (ZMod.unitOfCoprime a ha))⁻¹ c * sumEl φ f = sumEl φ fun b => c * f (yCl a b) := by
  intro M a _ ha R Γ _ _ φ c f
  unfold sumEl yCl
  rw [Finset.mul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulRight (ZMod.unitOfCoprime a ha))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have key : ((a : ZMod M))⁻¹ * ((b : ZMod M) * (a : ZMod M)) = (b : ZMod M) := by
    rw [mul_comm (b : ZMod M), ← mul_assoc, mul_comm _ (a : ZMod M), ZMod.coe_mul_inv_eq_one a ha, one_mul]
  rw [MonoidAlgebra.single_mul_single]
  simp only [Equiv.coe_mulRight, map_mul, mul_inv_rev, Units.val_mul, ZMod.coe_unitOfCoprime, key]
end UpperTheory.V.Stk
