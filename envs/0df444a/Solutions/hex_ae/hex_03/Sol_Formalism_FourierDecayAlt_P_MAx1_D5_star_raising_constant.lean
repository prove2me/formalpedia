-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.star_raising_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:58:37.625159+00:00
-- url     : https://prove2.me/submissions/fa409046-8783-4f4f-967a-67691a4e2413

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_00.hex_48.Thm_Formalism_FourierDecayAlt_P_MAx1_nab_gg
import Theorems.hex_8c.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fn_comm
import Theorems.hex_91.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_gg_ggi
import Theorems.hex_d7.hex_fa.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_nab_gg
import Theorems.hex_d7.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_alt
import Theorems.hex_1b.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_ggi
import Theorems.hex_8d.hex_d3.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_nabs
import Theorems.hex_d5.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_l0_eq_neg_nabla_sub
import Theorems.hex_2c.hex_5d.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_raising_constant_eq_nabla_star
import Theorems.hex_03.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_block_frame_conjugation_identity
import Theorems.hex_29.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_half
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_96.hex_94.Thm_Formalism_FourierDecayAlt_P_Fr9_l0_eq_neg_nabla_sub
import Theorems.hex_6b.hex_eb.Thm_Formalism_FourierDecayAlt_P_Mx2_nab_gg
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_0d.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx5_block_frame_conjugation_identity
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_b4.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx5_gg_ggi
import Theorems.hex_aa.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx5_l0_eq_neg_nabla_sub
import Theorems.hex_04.hex_d8.Thm_Formalism_FourierDecayAlt_P_Mx5_nab_gg
import Theorems.hex_49.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx5_raising_constant_eq_nabla_star
import Theorems.hex_6d.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx5_star_alt
import Theorems.hex_52.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx5_star_ggi
import Theorems.hex_77.hex_4a.Thm_Formalism_FourierDecayAlt_P_Mx5_star_half
import Theorems.hex_16.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx5_star_nabs
import Theorems.hex_13.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx6_star_alt
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (Y : ℂ) : star (m0A P D Y) = ggA P D * l0A P D (star Y) * ggiA P D := by
  rw [l0_eq_neg_nabla_sub, block_frame_conjugation_identity (ggA P D) (ggiA P D) (zbA P D) (nabA P D) (star Y + 1 / 2) (-1) (gg_ggi P D)
    (by rw [neg_smul, one_smul, sub_neg_eq_add]; exact nab_gg P D) (fn_comm P D _ _ _ _) (fn_comm P D _ _ _ _),
    raising_constant_eq_nabla_star, star_sub, star_neg, star_smul, star_mul, star_nabs, star_alt, star_ggi, star_sub, star_half]
  congr 2; ring
end Formalism.FourierDecayAlt.P.MAx1.D5
