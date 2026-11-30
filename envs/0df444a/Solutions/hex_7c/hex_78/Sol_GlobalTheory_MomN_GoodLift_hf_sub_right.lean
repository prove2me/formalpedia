-- Prove2me | solution 1 for GlobalTheory.MomN.GoodLift.hf_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:23:11.495558+00:00
-- url     : https://prove2.me/submissions/4fa950a4-fe60-4cd6-88ce-303a0f4ae56f

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne
import Definitions.hex_1f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrimeStatement
import Definitions.hex_1e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLift
import Theorems.hex_4f.hex_13.Thm_GlobalTheory_MomN_GoodLift_hf_add_right
import Theorems.hex_10.hex_85.Thm_GlobalTheory_MomN_GoodLift_hf_neg_right
import Theorems.hex_ed.hex_aa.Thm_GlobalTheory_HeisOps_hf_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.GoodLift
open GlobalTheory.MomOne.LiftChange
variable {g : ℕ} {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomN.GoodLift
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) (x y y' : Fin g → ℂ) :
    hf Hm x (y - y') = hf Hm x y - hf Hm x y' := by
  rw [sub_eq_add_neg, hf_add_right, hf_neg_right, ← sub_eq_add_neg]
end GlobalTheory.MomN.GoodLift
