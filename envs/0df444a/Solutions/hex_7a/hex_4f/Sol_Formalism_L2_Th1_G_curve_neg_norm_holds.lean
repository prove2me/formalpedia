-- Prove2me | solution 1 for Formalism.L2.Th1.G.curve_neg_norm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:11:04.133153+00:00
-- url     : https://prove2.me/submissions/71fcbe62-f172-4010-bbca-dcd4a8f65fd8

import Definitions.hex_27.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementR
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_38.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveFormalFirstLevelHolds
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Th1_G_WeierstrassCurveSeries_endoCurve_neg_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_7f.hex_c9.Thm_Formalism_L2_Th1_C_curveEndoR
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_60.hex_5b.Thm_Formalism_L2_Th1_C_phNormFromDatum
import Theorems.hex_f8.hex_71.Thm_Formalism_L2_Th1_C_phOIsPh
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS xPlus)
open Formalism.G (unitBall)
open WeierstrassCurveSeries
namespace Formalism.L2.Th1.G
theorem _root_.solution : CurveNegNorm := by
  intro K _ _ R W hW h2 s2
  obtain ⟨hlp, hwp, hA, -, -⟩ := curveFrame K R W hW
  have hPh : IsPh (wpReg W) s2 (logSer W) (Formalism.L2.Th1.B.phO s2 (wpReg W) (logSer W)) :=
    (phOIsPh K (wpReg W) (logSer W) s2 hlp.1 hlp.2.1).2
  have hm : (-1 : K) ∈ R := R.neg_mem R.one_mem
  have hE := curveEndoR K R W hW Empty id (fun _ => (0 : K)) (fun _ => (0 : K)) (-1) (-1)
    (endoCurve_neg_one W) (fun P => P.elim) (fun P => P.elim) (by simp) hm
    (by rw [inv_neg, inv_one]; exact hm) (by simp)
  exact phNormFromDatum K R (wpReg W) s2 (logSer W) (expSer W) _ (xS W) (W.b₂ / 12) Empty id _ _ _
    (-1) (-1) hlp hPh hwp hA h2 hE (by simp)
end Formalism.L2.Th1.G
