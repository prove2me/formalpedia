-- Prove2me | solution 1 for GlobalTheory.one_tmul_injective_of_isTorsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:00:23.673047+00:00
-- url     : https://prove2.me/submissions/61921803-2e30-4634-ad13-c0fea8df582b

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
variable {K}
open nonZeroDivisors
namespace GlobalTheory
theorem _root_.solution (K : Type*) [Field K] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (M : Type*) [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] :
    Function.Injective fun m : M => (1 : K) ⊗ₜ[R] m :=
  (IsLocalizedModule.injective_iff_isRegular R⁰ (TensorProduct.mk R K M 1)).2 fun c =>
    IsSMulRegular.of_ne_zero (nonZeroDivisors.ne_zero c.2)
end GlobalTheory
