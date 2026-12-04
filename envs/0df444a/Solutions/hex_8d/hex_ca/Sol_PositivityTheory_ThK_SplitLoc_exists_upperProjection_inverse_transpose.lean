-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.exists_upperProjection_inverse_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:02.921751+00:00
-- url     : https://prove2.me/submissions/cad8477d-6def-4ffc-9805-5cdedbf263e2

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_33.hex_f2.Thm_PositivityTheory_ThK_SplitLoc_upperProjection_blockUpper_transpose
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_32.hex_6e.Thm_GlobalTheory_SplitFlip_invT_inv_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a a' : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution {b : GL (Fin (a + a')) k} (hb : IsBlockUpper b) {dA : kˣ} (h1 : (dA : k) = (blkA b).det) :
    ∃ C : GL (Fin a) k, gdet C = dA ∧
      C.val * (X0 k (finSumFinEquiv (m := a) (n := a')) * (invT b).val) = X0 k (finSumFinEquiv (m := a) (n := a')) := by
  have hd : ((blkA b)ᵀ).det ≠ 0 := by rw [det_transpose, ← h1]; exact dA.ne_zero
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, Units.ext ((det_transpose _).trans h1.symm), ?_⟩
  rw [show (GeneralLinearGroup.mkOfDetNeZero _ hd).val = (blkA b)ᵀ from rfl, ← Matrix.mul_assoc,
    ← upperProjection_blockUpper_transpose hb, Matrix.mul_assoc, ← invT_inv_val, Units.inv_mul, Matrix.mul_one]
end PositivityTheory.ThK.SplitLoc
