-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.levNab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:38:48.306636+00:00
-- url     : https://prove2.me/submissions/1a778e0c-4f49-445e-8d92-73a62d5b37c7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_71.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_vz_ne
import Theorems.hex_a7.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx1_eci
import Theorems.hex_f4.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_nabla_zeta_comm
import Theorems.hex_73.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx1_nab_zi
import Theorems.hex_a0.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx1_nab_zb
import Theorems.hex_00.hex_48.Thm_Formalism_FourierDecayAlt_P_MAx1_nab_gg
import Theorems.hex_0e.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_nab_ggi
import Theorems.hex_9e.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_nab_cf
import Theorems.hex_c6.hex_e3.Thm_Formalism_FourierDecayAlt_P_MAx1_cf_c
import Theorems.hex_a0.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx1_cf_cb
import Theorems.hex_bf.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx1_cf_ci
import Theorems.hex_b2.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx1_cf_cbi
import Theorems.hex_35.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx1_vz_ne
import Theorems.hex_bc.hex_e9.Thm_Formalism_FourierDecayAlt_P_Mx2_cf_c
import Theorems.hex_fe.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx2_cf_cb
import Theorems.hex_bd.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx2_cf_cbi
import Theorems.hex_0d.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx2_cf_ci
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx2_eci
import Theorems.hex_bc.hex_d1.Thm_Formalism_FourierDecayAlt_P_Mx2_nab_cf
import Theorems.hex_6b.hex_eb.Thm_Formalism_FourierDecayAlt_P_Mx2_nab_gg
import Theorems.hex_32.hex_46.Thm_Formalism_FourierDecayAlt_P_Mx2_nab_ggi
import Theorems.hex_43.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx2_nab_zb
import Theorems.hex_90.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx2_nab_zi
import Theorems.hex_f9.hex_16.Thm_Formalism_FourierDecayAlt_P_Mx2_nabla_zeta_comm
import Theorems.hex_de.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx2_vz_ne
import Theorems.hex_f7.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx4_eci
import Theorems.hex_ca.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx4_vz_ne
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_04.hex_d8.Thm_Formalism_FourierDecayAlt_P_Mx5_nab_gg
import Theorems.hex_ad.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx5_nabla_zeta_comm
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [hF : Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : LevNab := by
  intro P D _
  have hL : D.Laws P.TT := Fact.out
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nabla_zeta_comm hL _
  · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_zi hL _
  · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_zb hL _
  · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_cf hL _ _ _ (by rw [eci hL, if_neg vz_ne]) (by rw [eci hL, if_neg vz_ne.symm])
  · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_gg hL _
  · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_ggi hL _
  · rintro x (((⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩)
    · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_cf hL _ _ _ (cf_c hL m).1 (cf_cb hL m).2
    · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_cf hL _ _ _ (cf_ci hL m).1 (cf_cbi hL m).2
    · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_cf hL _ _ _ (cf_cb hL m).1 (cf_c hL m).2
    · (simp only [pA, pbA, cA, ciA, cbA, cbiA, zA, ziA, zbA, zbiA, ggA, ggiA, nabA_eq, nabsA_eq, sc, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub, ← Matrix.diagonal_one]; congr 1; funext π); exact nab_cf hL _ _ _ (cf_cbi hL m).1 (cf_ci hL m).2
end Formalism.FourierDecayAlt.P.MAx1
