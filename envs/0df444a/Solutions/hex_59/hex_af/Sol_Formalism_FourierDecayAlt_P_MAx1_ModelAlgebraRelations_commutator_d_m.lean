-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.commutator_d_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:15:01.519195+00:00
-- url     : https://prove2.me/submissions/d642e156-200f-456d-8029-a78a1decc2fc

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f0.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good_star
import Theorems.hex_d8.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_relation_diagonal_right
import Theorems.hex_71.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_dA
import Theorems.hex_5d.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_lA
import Theorems.hex_86.hex_d6.Thm_Formalism_FourierDecayAlt_P_Mx6_good_star
import Theorems.hex_3a.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_relation_diagonal_right
import Theorems.hex_d4.hex_52.Thm_Formalism_FourierDecayAlt_P_Mx6_star_dA
import Theorems.hex_ee.hex_0a.Thm_Formalism_FourierDecayAlt_P_Mx6_star_lA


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
theorem _root_.solution (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (dA P D u * mt P D v - mt P D v * dA P D u) = -((mt P D u - mt P D v) * dA P D u) := by
  have h := congrArg star (lowering_relation_diagonal_right P D (star u) (star v) (good_star P hu) (good_star P hv))
  simp only [star_smul, star_sub, star_mul, star_neg, star_star, star_dA, star_lA] at h
  simp only [mul_sub, sub_mul, smul_sub] at h ⊢
  linear_combination (norm := module) (-1 : ℂ) • h
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
