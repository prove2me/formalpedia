-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.Ss_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:24:57.808168+00:00
-- url     : https://prove2.me/submissions/7ce6e6fb-eda7-4e3f-8cac-3cfdfdaf6a78

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_4f.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_kap
import Theorems.hex_01.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_kap
import Theorems.hex_ba.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_S_shift
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_b4.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_S_shift
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap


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
theorem _root_.solution (l : ℕ) (f g : Ty P → ℂ) (h : ∀ π π', Up P l π π' → g π' = f π) :
    star (SS P D l) * kap P D g = kap P D f * star (SS P D l) := by
  have h1 := S_shift P D l (fun π => star (f π)) (fun π => star (g π)) (fun π π' hu => by rw [h π π' hu])
  have h2 := congrArg star h1
  rw [star_mul, star_mul, star_kap, star_kap] at h2
  simpa using h2
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
