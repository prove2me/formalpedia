-- Prove2me | solution 1 for GlobalTheory.mem_annihilator_ker_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:39:15.975085+00:00
-- url     : https://prove2.me/submissions/bc9517e4-302b-4436-8875-d961900172d1

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_1d.hex_50.Thm_GlobalTheory_forall_ker_mul_eq_zero_iff
import Theorems.hex_b8.hex_4d.Thm_GlobalTheory_mem_annihilator_iff_forall_mul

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
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']
namespace GlobalTheory
theorem _root_.solution {ε : D →ₐ[R] R} {Λ : D} :
    Λ ∈ (RingHom.ker ε).annihilator ↔ ∀ w : D, w * Λ = ε w • Λ :=
  mem_annihilator_iff_forall_mul.trans (forall_ker_mul_eq_zero_iff ε Λ)
end GlobalTheory
