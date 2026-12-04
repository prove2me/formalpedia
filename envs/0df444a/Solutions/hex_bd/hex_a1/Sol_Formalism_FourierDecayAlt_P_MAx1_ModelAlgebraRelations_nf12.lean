-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.nf12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:16.235253+00:00
-- url     : https://prove2.me/submissions/4b63e800-ccf0-4bca-9363-6bdd170e818b

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_5d.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_raising_operator_absorb
import Theorems.hex_90.hex_e8.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_Lamsx
import Theorems.hex_15.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_raising_constant_eq_shift
import Theorems.hex_7d.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lams_sc
import Theorems.hex_d4.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Gg
import Theorems.hex_89.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ns_g__89b949
import Theorems.hex_87.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_cz_g
import Theorems.hex_6d.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mt_eq
import Theorems.hex_cc.hex_a2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_x_Ns
import Theorems.hex_64.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_cz
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_2b.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_Gg__2bb78f
import Theorems.hex_47.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_Lamsx
import Theorems.hex_cb.hex_7d.Thm_Formalism_FourierDecayAlt_P_Mx6_Lams_sc
import Theorems.hex_fe.hex_b0.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_g__feb0d2
import Theorems.hex_4a.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx6_cz_g
import Theorems.hex_7b.hex_13.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_cz
import Theorems.hex_1e.hex_64.Thm_Formalism_FourierDecayAlt_P_Mx6_mt_eq
import Theorems.hex_3f.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_constant_eq_shift
import Theorems.hex_0d.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_operator_absorb
import Theorems.hex_be.hex_38.Thm_Formalism_FourierDecayAlt_P_Mx6_x_Ns
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_e7.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx7_raising_constant_eq_shift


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
theorem _root_.solution {u : ℂ} (hu : Good P u) : t12 P D u = mt P D u * t22 P D u := by
  rw [t12, t22, mt_eq, raising_operator_absorb _ _ _ _ _ _ _ (Ns_g P D) (x_Ns P D u) (Gg P D) (cz_g P D) (kap_cz P D _).symm (Lams_sc P D _ _),
    L4.Lamsx P D hu, raising_constant_eq_shift]
  congr 4
  ring
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
