-- Prove2me | solution 1 for GlobalTheory.smul_smul_eq_of_forall_ker_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:10:48.848905+00:00
-- url     : https://prove2.me/submissions/5896ca06-e217-4490-9af0-f05660819a61

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_1d.hex_50.Thm_GlobalTheory_forall_ker_mul_eq_zero_iff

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
variable {R : Type*} [CommRing R]
variable {D : Type*} [Ring D] [Algebra R D] {M : Type*} [AddCommGroup M] [Module R M] [Module D M]
  [IsScalarTower R D M]
namespace GlobalTheory
theorem _root_.solution {ε : D →ₐ[R] R} {Λ : D}
    (hΛ : ∀ w ∈ RingHom.ker ε, w * Λ = 0) (m : M) (w : D) : w • Λ • m = ε w • Λ • m := by
  rw [← mul_smul, (forall_ker_mul_eq_zero_iff ε Λ).1 hΛ, smul_assoc]
end GlobalTheory
