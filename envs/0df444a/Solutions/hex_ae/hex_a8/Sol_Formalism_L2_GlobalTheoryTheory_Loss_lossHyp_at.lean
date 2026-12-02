-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.lossHyp_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:29:17.742571+00:00
-- url     : https://prove2.me/submissions/ab78c4b3-52f5-46e9-ab83-d4fa07989316

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_bd.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_T_not_inert
import Theorems.hex_ef.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_ask_at__ef9f32
import Theorems.hex_38.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_Loss_served_le
import Theorems.hex_61.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_Loss_high_gt
import Theorems.hex_7e.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_Loss_nonserved_zero
import Theorems.hex_8c.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_Loss_loss_bound_at
import Theorems.hex_b8.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_Loss_side_at
import Theorems.hex_3c.hex_40.Thm_Formalism_L2_GlobalTheoryTheory_Loss_unitRule_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) (hG : LinkG_at X K C bo) (P : Par) (tie : ParTie P L K C bo Cr) (hbo : 0 ≤ bo)
    (hLa : 0 ≤ L.LaG) (hp0 : L.sc.p0 D.R.k ≤ L.sc.X') :
    ParametersHyp P (PsAt L) (SizeData₂.lifts D) (TTv D) (ldAt X K C bo) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, eX, -, -, -⟩ := side_at X K Cr C bo H P tie hbo hLa hp0
  refine ⟨unitRule_at X K C bo, s1, s2, s3, fun p hp h => ?_, fun p hp h => ?_, fun p hp h => loss_bound_at X K Cr C bo H (T_not_inert D) (fun j hj t p hp hI => ask_at X K Cr C bo H j hj t p hp hI) hG p hp h,
    fun p hp h => ?_, fun p hp _ => s4 p hp, fun p hp _ => s5 p hp, s6⟩
  · rw [eX]; exact served_le X K Cr H (T_not_inert D) p hp h
  · rw [eX]; exact high_gt X K p h
  · obtain ⟨a1, a2⟩ := nonserved_zero X K Cr H (T_not_inert D) p hp h
    exact ⟨fun j _ => a1 j, a2⟩
end Formalism.L2.GlobalTheoryTheory.Loss
