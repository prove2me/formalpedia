-- Prove2me | solution 1 for GlobalTheory.CMVal.PicFin.mul_mem_hatO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:59:44.805858+00:00
-- url     : https://prove2.me/submissions/d743ae88-6e03-401d-892f-0a3f0cc7186f

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_f7.hex_63.Thm_GlobalTheory_CMVal_algebraMap_mem_hatO
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_IntDense_mem_of_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.PicFin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.PicFin
theorem _root_.solution {c : Ideal (OF E)} {n : OF E} (hn : n ∈ c) {y : Af E}
    (hy : ∀ v, y v ∈ v.adicCompletionIntegers E) : algebraMap E (Af E) (algebraMap (OF E) E n) * y ∈ hatO c := by
  refine GlobalTheory.IntDense.mem_of_isClosed E (C := {y | algebraMap E (Af E) (algebraMap (OF E) E n) * y ∈ hatO c})
    ((Subring.isClosed_topologicalClosure _).preimage (continuous_const.mul continuous_id)) (fun b => ?_) y hy
  show _ * _ ∈ hatO c
  rw [← map_mul]
  refine algebraMap_mem_hatO (mem_orderC.2 ⟨0, algebraMap (OF E) (𝓞 E) n * b,
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hn), ?_⟩)
  rw [map_zero, zero_add, map_mul]
  rfl
end GlobalTheory.CMVal.PicFin
