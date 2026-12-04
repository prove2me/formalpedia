-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.comm_dt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:50:22.485227+00:00
-- url     : https://prove2.me/submissions/c5bfea9c-6b84-457d-9aa1-8363f8ea35dd

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1b.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_comm
import Theorems.hex_d4.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_gG__d437b8
import Theorems.hex_d4.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Gg
import Theorems.hex_bd.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_g__bd0712
import Theorems.hex_57.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_G
import Theorems.hex_22.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_absCC
import Theorems.hex_2b.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_Gg__2bb78f
import Theorems.hex_dd.hex_e3.Thm_Formalism_FourierDecayAlt_P_Mx6_absCC
import Theorems.hex_98.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_gG
import Theorems.hex_cd.hex_91.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_G
import Theorems.hex_58.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_comm
import Theorems.hex_63.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_g__636104


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
theorem _root_.solution (u v : ℂ) : dA P D v * t22 P D u = t22 P D u * dA P D v := by
  simp only [dA, t22, xA, smul_mul_assoc, mul_smul_comm]
  rw [absCC _ _ _ _ ((Gg P D).trans (gG P D).symm) (kap_comm P D _ _) (kap_g P D _) (kap_G P D _)]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
