-- Prove2me | solution 1 for GlobalTheory.pi_single_mem_annihilator_ker_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:33.511138+00:00
-- url     : https://prove2.me/submissions/9c42c48c-94ed-4410-b98c-7de94c5f61e3

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_4d.hex_ed.Thm_GlobalTheory_mem_annihilator_ker_iff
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
variable {R : Type*} [CommRing R]
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']
namespace GlobalTheory
theorem _root_.solution {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] {i : ι} {ε : A i →ₐ[R] R} {Λ : A i} :
    Pi.single i Λ ∈ (RingHom.ker (ε.comp (Pi.evalAlgHom R A i))).annihilator ↔
      Λ ∈ (RingHom.ker ε).annihilator := by
  simp only [mem_annihilator_ker_iff]
  refine ⟨fun h w => by simpa using congrFun (h (Pi.single i w)) i, fun h w => funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using h (w j)
  · simp [hj]
end GlobalTheory
