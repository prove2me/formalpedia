-- Prove2me | solution 1 for GlobalTheory.JSW.MirCinf.SecAffine.htInf_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:18:53.37017+00:00
-- url     : https://prove2.me/submissions/d29a822f-90d0-487c-8a7a-e38172565653

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_cb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralArchimedeanMatricesLeftMulJacobianStatement
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralBoundSmoothStatement
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingAffineFamilyEqIntegralKernel
import Theorems.hex_ff.hex_a7.Thm_GlobalTheory_JSW_htGL_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf GlobalTheory.JSW.MirCinf.SecAffine
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.JSW.MirCinf.SecAffine
theorem _root_.solution (g : GL (Fin n) (Cinf E)) : htInf g⁻¹ = htInf g := by
  unfold htInf
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_inv, htGL_inv]
end GlobalTheory.JSW.MirCinf.SecAffine
