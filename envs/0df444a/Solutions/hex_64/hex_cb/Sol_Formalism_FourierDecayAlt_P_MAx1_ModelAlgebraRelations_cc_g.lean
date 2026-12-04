-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.cc_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:50:17.351643+00:00
-- url     : https://prove2.me/submissions/b75c125c-6a80-439a-a437-ae1c81b0ecf5

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_b2.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mem_zb
import Theorems.hex_02.hex_62.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mem_g__0262d3
import Theorems.hex_68.hex_05.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_fcomm
import Theorems.hex_d4.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_gG__d437b8
import Theorems.hex_d4.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Gg
import Theorems.hex_f6.hex_6e.Thm_Formalism_FourierDecayAlt_P_Fr8_fcomm
import Theorems.hex_2b.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_Gg__2bb78f
import Theorems.hex_64.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_fcomm
import Theorems.hex_98.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_gG
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc
import Theorems.hex_96.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_g__96e78a
import Theorems.hex_e3.hex_52.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_zb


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
theorem _root_.solution : cc P D * ggA P D = ggA P D * cc P D := by
  unfold cc; rw [mul_assoc, Gg, mul_one, lc (fcomm P D (mem_g P D) (mem_zb P D)), gG, mul_one]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
