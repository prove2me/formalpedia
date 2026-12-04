-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.N_cz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:01.525523+00:00
-- url     : https://prove2.me/submissions/eb0cdd31-69f7-406d-b9df-b15e63154ff2

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_15.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_abs_Ncz
import Theorems.hex_d4.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_gG__d437b8
import Theorems.hex_26.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_g_def
import Theorems.hex_29.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_besselUnipotent_mulVec_middle_vec
import Theorems.hex_cd.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_nabla_star_gamma_relations
import Theorems.hex_38.hex_ad.Thm_Formalism_FourierDecayAlt_P_Mx6_abs_Ncz
import Theorems.hex_b0.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_besselUnipotent_mulVec_middle_vec
import Theorems.hex_98.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_gG
import Theorems.hex_36.hex_de.Thm_Formalism_FourierDecayAlt_P_Mx6_g_def
import Theorems.hex_70.hex_2e.Thm_Formalism_FourierDecayAlt_P_Mx6_nabla_star_gamma_relations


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
theorem _root_.solution : nabA P D * cz P D = cz P D * nabA P D - (P.TT : ℂ) • (ggiA P D * ggiA P D) :=
  abs_Ncz _ _ _ _ _ _ (g_def P D) (gG P D) (besselUnipotent_mulVec_middle_vec P D) (nabla_star_gamma_relations P D)
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
