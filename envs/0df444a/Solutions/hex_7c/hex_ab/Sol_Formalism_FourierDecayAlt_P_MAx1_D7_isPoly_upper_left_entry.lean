-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.isPoly_upper_left_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:27:05.410054+00:00
-- url     : https://prove2.me/submissions/e2f8d0b3-de46-4c2d-bc99-260d3754e26c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_d9.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_const
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_19.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_xA
import Theorems.hex_3b.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_S21
import Theorems.hex_c2.hex_de.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_S12
import Theorems.hex_ca.hex_fa.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_quartic_sum
import Theorems.hex_3d.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_const
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_d0.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_xA
import Theorems.hex_b5.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_w
import Theorems.hex_d5.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_lowering_constant
import Theorems.hex_75.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_raising_constant
import Theorems.hex_f1.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_S21
import Theorems.hex_f9.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_S12
import Theorems.hex_4f.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_quartic_sum
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_1c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_97.hex_d6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_S12
import Theorems.hex_0d.hex_ab.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_S21
import Theorems.hex_00.hex_6d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_quartic_sum
import Theorems.hex_9b.hex_45.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_xA
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_36.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_const
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_9a.hex_27.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_S12
import Theorems.hex_f6.hex_24.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_S21
import Theorems.hex_07.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_lowering_constant
import Theorems.hex_6f.hex_f9.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_quartic_sum
import Theorems.hex_55.hex_2c.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_raising_constant
import Theorems.hex_f4.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_w
import Theorems.hex_90.hex_55.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_xA
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] : IsPoly (t11 P D) :=
  (((((IsPoly.const (ggiA P D)).mul (isPoly_w P D)).add
    ((((IsPoly.const (ggA P D)).mul (isPoly_xA P D)).mul (isPoly_raising_constant P D)).mul (isPoly_lowering_constant P D))).add
    ((((IsPoly.const (ggA P D)).mul (isPoly_raising_constant P D)).mul (IsPoly.const (ggiA P D))).mul (isPoly_S21 P D))).add
    ((isPoly_S12 P D).mul (isPoly_lowering_constant P D))).add ((IsPoly.const (ggiA P D)).mul (isPoly_quartic_sum P D))
end Formalism.FourierDecayAlt.P.MAx1.D7
