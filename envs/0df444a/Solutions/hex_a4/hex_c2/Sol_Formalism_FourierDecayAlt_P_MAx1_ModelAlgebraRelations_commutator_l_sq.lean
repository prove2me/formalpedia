-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.commutator_l_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:12:40.562761+00:00
-- url     : https://prove2.me/submissions/098c3197-4fa5-4c8e-885f-b5b2b54b5485

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_82.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lA_eq
import Theorems.hex_32.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_raising_pair_relation
import Theorems.hex_d9.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam3
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_6e.hex_3c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lam_sc
import Theorems.hex_94.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_G
import Theorems.hex_f8.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_cc
import Theorems.hex_09.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_G_cc__0907d5
import Theorems.hex_fe.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_Lam
import Theorems.hex_f5.hex_d7.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lam_cc
import Theorems.hex_ac.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_half
import Theorems.hex_28.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx6_G_cc
import Theorems.hex_9b.hex_a8.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam3
import Theorems.hex_5d.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx6_Lam_cc
import Theorems.hex_a1.hex_a0.Thm_Formalism_FourierDecayAlt_P_Mx6_Lam_sc
import Theorems.hex_7b.hex_76.Thm_Formalism_FourierDecayAlt_P_Mx6_N_G
import Theorems.hex_09.hex_83.Thm_Formalism_FourierDecayAlt_P_Mx6_N_Lam
import Theorems.hex_ea.hex_56.Thm_Formalism_FourierDecayAlt_P_Mx6_N_cc
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_42.hex_cd.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_pair_relation
import Theorems.hex_fb.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx7_lA_eq
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift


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
theorem _root_.solution (hC : SSComm) (hS : NabSS) (hP : P.OK) (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (lA P D u * lA P D v - lA P D v * lA P D u) = (lA P D u - lA P D v) * (lA P D u - lA P D v) := by
  have h := raising_pair_relation (nabA P D) (cc P D) (ggiA P D) (abelian₂ P D u) (abelian₂ P D v) (u + 1 / 2) (v + 1 / 2)
    (N_cc P D) (N_G P D) (N_Lam P D hS u) (N_Lam P D hS v) (G_cc P D) (Lam_cc P D u) (Lam_cc P D v)
    (Lam_sc P D _ _) (Lam_sc P D _ _) (by rw [half]; exact L3.Lam3 P D hC hP u v hu hv)
  rw [half] at h
  rw [lA_eq, lA_eq, lowering_constant_eq_shift, lowering_constant_eq_shift]
  exact h
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
