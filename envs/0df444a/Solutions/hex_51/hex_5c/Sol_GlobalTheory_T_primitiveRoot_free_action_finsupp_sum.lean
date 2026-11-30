-- Prove2me | solution 1 for GlobalTheory.T.primitiveRoot_free_action_finsupp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:17:08.257524+00:00
-- url     : https://prove2.me/submissions/83d568c4-e664-478a-84f7-656db958c31a

import Mathlib
import Definitions.hex_a5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootFreeActionFinsuppSum
import Mathlib
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_b0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootFreeActionFinsuppSumStatement
import Theorems.hex_fd.hex_40.Thm_GlobalTheory_EtC_FreeActSum_free_act_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] [Nontrivial A] (ζ : Prim q A) (ι : Type) (s : Finset ι) (c : ι → ULift.{1} (ZMod q)) (a : ι → ℕ) (v w : ι → Aˣ), (∀ i ∈ s, (w i : A) = ζ.1 ^ a i * v i) → (∑ i ∈ s, (Finsupp.single (w i) (c i) - Finsupp.single (v i) (c i))) = 0 → ∑ i ∈ s, (c i).down * (a i : ZMod q) = 0 := by
  first | (exact @GlobalTheory.EtC.FreeActSum.free_act_sum) | (exact GlobalTheory.EtC.FreeActSum.free_act_sum) | (intros; apply GlobalTheory.EtC.FreeActSum.free_act_sum  <;> assumption)
end _root_.GlobalTheory.T
