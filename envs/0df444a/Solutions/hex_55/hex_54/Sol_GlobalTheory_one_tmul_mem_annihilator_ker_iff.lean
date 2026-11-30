-- Prove2me | solution 1 for GlobalTheory.one_tmul_mem_annihilator_ker_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:57:38.673248+00:00
-- url     : https://prove2.me/submissions/9dc486e9-1f28-488e-9438-f779bc4c96de

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_b8.hex_4d.Thm_GlobalTheory_mem_annihilator_iff_forall_mul
import Theorems.hex_5e.hex_bf.Thm_GlobalTheory_one_tmul_mem_annihilator_ker
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
variable {K}
namespace GlobalTheory
theorem _root_.solution (hD : Function.Injective fun d : D => (1 : K) ⊗ₜ[R] d)
    {ε : D →ₐ[R] R} {Λ : D} :
    (1 : K) ⊗ₜ[R] Λ ∈ (RingHom.ker (augmentationBaseChange K ε)).annihilator ↔
      Λ ∈ (RingHom.ker ε).annihilator := by
  refine ⟨fun h => mem_annihilator_iff_forall_mul.2 fun w hw => hD ?_,
    one_tmul_mem_annihilator_ker K⟩
  have := mem_annihilator_iff_forall_mul.1 h (1 ⊗ₜ w)
    (by simp [RingHom.mem_ker, RingHom.mem_ker.1 hw])
  simpa using this
end GlobalTheory
