-- Prove2me | solution 2 for GlobalTheory.finrank_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:25.834699+00:00
-- url     : https://prove2.me/submissions/3f096cfe-e1a1-4c03-8171-7cf472709ccf

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_75.hex_f9.Thm_GlobalTheory_annihilator_ker_restrictScalars_eq_span
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_existsUnique_mem_annihilator_ker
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
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory
theorem _root_.solution {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FormallyUnramified K A] [Algebra.EssFiniteType K A] (ε : A →ₐ[K] K) :
    Module.finrank K ((RingHom.ker ε).annihilator.restrictScalars K) = 1 := by
  obtain ⟨e, ⟨he, he1⟩, -⟩ := existsUnique_mem_annihilator_ker ε
  rw [annihilator_ker_restrictScalars_eq_span he he1]
  exact finrank_span_singleton fun h => by simp [h] at he1
end GlobalTheory
