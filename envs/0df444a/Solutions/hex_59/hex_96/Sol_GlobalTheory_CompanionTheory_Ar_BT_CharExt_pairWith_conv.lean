-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharExt.pairWith_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:43:57.978034+00:00
-- url     : https://prove2.me/submissions/44b36325-e34c-45ba-9631-4548bc21336d

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Theorems.hex_c7.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_sum_conv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}
namespace GlobalTheory.CompanionTheory.Ar.BT.CharExt
theorem _root_.solution {c : T → K} (hc : ∀ x y, c (x * y) = c x * c y) (l m : T → K) :
    pairWith (R := R) c (conv l m) = pairWith (R := R) c l * pairWith (R := R) c m := by
  simp only [pairWith, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_conv_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hc]; ring
end GlobalTheory.CompanionTheory.Ar.BT.CharExt
