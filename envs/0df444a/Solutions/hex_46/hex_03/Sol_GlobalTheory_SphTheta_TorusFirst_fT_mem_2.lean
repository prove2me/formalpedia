-- Prove2me | solution 2 for GlobalTheory.SphTheta.TorusFirst.fT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:24.926224+00:00
-- url     : https://prove2.me/submissions/a7e8f8c4-2ab9-4ffc-8e5c-81f1c94bc946

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_70.hex_92.Thm_GlobalTheory_SphTheta_TorusFirst_mem_latT
import Theorems.hex_a4.hex_71.Thm_GlobalTheory_SphTheta_TorusFirst_liftR_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SphTheta.TorusFirst
theorem _root_.solution {ϖ : L} (hϖ : ϖ ≠ 0) {n n' : ℕ} (k : Fin (n / 2)) (y : Fin n' → ResF L) :
    fT ϖ n n' k y ∈ latT ϖ n n' k := by
  rw [mem_latT]
  intro r j
  rw [mul_diagonal]
  unfold fT dTor
  split_ifs with h
  · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hϖ, one_mul]; exact liftR_mem _
  · rw [zero_mul]; exact zero_mem _
  · rw [zero_mul]; exact zero_mem _
end GlobalTheory.SphTheta.TorusFirst
