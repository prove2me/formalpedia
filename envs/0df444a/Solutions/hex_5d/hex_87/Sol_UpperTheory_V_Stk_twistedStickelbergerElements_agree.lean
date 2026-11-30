-- Prove2me | solution 1 for UpperTheory.V.Stk.twistedStickelbergerElements_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:41:01.088322+00:00
-- url     : https://prove2.me/submissions/81d27882-3a58-4d5a-98ea-b1d6c26db8b1

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_d5.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SingleInvMulGroupRingSumOverUnitsInv
import Definitions.hex_ea.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_Bridge
import Theorems.hex_36.hex_40.Thm_UpperTheory_V_B4_coefMap_single
import Theorems.hex_61.hex_b3.Thm_UpperTheory_V_Stk_single_inv_mul_groupRingSumOverUnitsInv
import Theorems.hex_30.hex_63.Thm_UpperTheory_V_Stk_sumEl_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V
namespace UpperTheory.V.Stk
theorem _root_.solution :
    ∀ (M a : ℕ) [NeZero M] (ha : a.Coprime M) (Γ : Type) [CommGroup Γ] (φ : (ZMod M)ˣ →* Γ) (k : ℕ),
      B4.yEl k a ha φ = Stk.yForm k a φ ∧ B4.ytEl k a φ = Stk.ytEl k a φ ∧ B4.xEl a φ = Stk.xEl a φ ∧
      B4.coefMap ℚ Γ = Stk.cf ℚ Γ := by
  intro M a _ ha Γ _ φ k
  refine ⟨?_, rfl, rfl, ?_⟩
  · have e : B4.sumEl φ (B4.Ek M k) = Stk.sumEl φ (Stk.Ev M k) := rfl
    have hneg : ∀ f : ZMod M → ℚ, (Stk.sumEl φ fun b => -f b) = -Stk.sumEl φ f := by
      intro f
      simp [Stk.sumEl, Finset.sum_neg_distrib]
    have hE : Stk.Eva M k a =
        fun b => Stk.Ev M k b + -((a : ℚ) ^ k * Stk.Ev M k (Stk.yCl a b)) := by
      funext b
      simp [Stk.Eva, sub_eq_add_neg]
    simp only [B4.yEl, B4.thetaEl]
    rw [e, sub_mul, one_mul, mul_neg, Stk.single_inv_mul_groupRingSumOverUnitsInv, Stk.yForm, hE, Stk.sumEl_add, hneg]
    abel
  · apply MonoidAlgebra.ringHom_ext
    · intro n
      simp [B4.coefMap_single]
    · intro g
      simp [B4.coefMap_single]
end UpperTheory.V.Stk
