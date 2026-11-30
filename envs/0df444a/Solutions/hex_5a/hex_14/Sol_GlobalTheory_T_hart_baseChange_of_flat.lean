-- Prove2me | solution 1 for GlobalTheory.T.hart_baseChange_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:51:17.163563+00:00
-- url     : https://prove2.me/submissions/f2d6d0f4-acfa-4f67-9cb7-2230d1985628

import Mathlib
import Definitions.hex_a4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HartTensorOfFlat
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_d5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HartTensorOfFlatStatement
import Theorems.hex_67.hex_6f.Thm_GlobalTheory_GoodEtale_hart_tensor_of_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A R M O : Type) [CommRing A] [IsNoetherianRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] [CommRing O] [Algebra R O] [Algebra A O] [IsScalarTower A R O]
    [Module.Flat R O], GlobalTheory.GoodEtale.Hart A R M → GlobalTheory.GoodEtale.Hart A O (O ⊗[R] M) := by
  first | (exact @GlobalTheory.GoodEtale.hart_tensor_of_flat) | (exact GlobalTheory.GoodEtale.hart_tensor_of_flat) | (intros; apply GlobalTheory.GoodEtale.hart_tensor_of_flat  <;> assumption)
end _root_.GlobalTheory.T
