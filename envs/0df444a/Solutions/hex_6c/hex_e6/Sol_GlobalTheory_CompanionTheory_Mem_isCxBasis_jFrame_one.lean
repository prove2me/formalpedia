-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Mem.isCxBasis_jFrame_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:32.359715+00:00
-- url     : https://prove2.me/submissions/48c20139-4f98-4b9f-9575-09ae31c8a651

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted
import Theorems.hex_0f.hex_7e.Thm_GlobalTheory_CompanionTheory_Mem_jFrame_one_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mem
variable {K : Type} [Field K]
attribute [instance] Chain.inst1 Chain.inst2 Chain.inst3
namespace GlobalTheory.CompanionTheory.Mem
theorem _root_.solution {n : ℕ} (σ : K →+* ℂ) : IsCxBasis σ (jFrame σ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have h : (fun i => jFrame σ (1 : Matrix (Fin n) (Fin n) ℂ) (Pi.single i 1)) =
      fun i => EuclideanSpace.basisFun (Fin n) ℂ i := funext (jFrame_one_single σ)
  refine ⟨?_, ?_⟩
  · rw [h]; exact (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.linearIndependent
  · rw [h]
    exact (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq
end GlobalTheory.CompanionTheory.Mem
