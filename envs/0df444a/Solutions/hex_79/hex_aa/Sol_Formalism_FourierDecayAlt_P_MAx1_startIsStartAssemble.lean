-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.startIsStartAssemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:53.004413+00:00
-- url     : https://prove2.me/submissions/e0fe1ca5-3b98-4c70-bdb1-62afcce5ebc9

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_66.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_isStart_smul
import Theorems.hex_a3.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_sgn_sq
import Theorems.hex_7a.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_sgn_star
import Theorems.hex_e0.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_qC_real
import Theorems.hex_6f.hex_5e.Thm_Formalism_FourierDecayAlt_P_Mx8_isStart_smul
import Theorems.hex_35.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx8_qC_real
import Theorems.hex_cd.hex_06.Thm_Formalism_FourierDecayAlt_P_Mx8_sgn_sq
import Theorems.hex_ef.hex_e1.Thm_Formalism_FourierDecayAlt_P_Mx8_sgn_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt Matrix Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : StartIsStartAssemble := by
  intro hH hR hD P D _ hP l
  exact WeylSymmetry.isStart_smul (QQr P D) (qC P) (sgn P l) (WeylSymmetry.sgn_sq P D l) (WeylSymmetry.sgn_star P D l)
    ⟨fun Y hY => by rw [hH P D hP Y, hY], hR P D hP, hD P D hP, WeylSymmetry.qC_real P D⟩
end Formalism.FourierDecayAlt.P.MAx1
