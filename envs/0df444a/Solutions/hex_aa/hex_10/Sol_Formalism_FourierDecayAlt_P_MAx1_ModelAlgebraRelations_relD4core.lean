-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.relD4core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:27:09.44513+00:00
-- url     : https://prove2.me/submissions/01d8d38f-e0db-4615-b286-21c93f846f22

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_69.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sc
import Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sc_mul
import Theorems.hex_66.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_sc
import Theorems.hex_82.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lA_eq
import Theorems.hex_5b.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_commutator_identity_four
import Theorems.hex_9b.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_scalar_partial_fraction_identity
import Theorems.hex_7e.hex_53.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_Lam4
import Theorems.hex_56.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_sc_mul
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_6e.hex_3c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lam_sc
import Theorems.hex_7d.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lams_sc
import Theorems.hex_94.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_G
import Theorems.hex_ad.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ns_G
import Theorems.hex_f2.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ns_cc
import Theorems.hex_bd.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_cz
import Theorems.hex_09.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_G_cc__0907d5
import Theorems.hex_b6.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_G_cz__b6c2c4
import Theorems.hex_32.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_cz_cc
import Theorems.hex_3f.hex_5a.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_G_sc__3f5a87
import Theorems.hex_e9.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ns_Lam
import Theorems.hex_d2.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_Lams
import Theorems.hex_6d.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mt_eq
import Theorems.hex_f5.hex_d7.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lam_cc
import Theorems.hex_d2.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lam_cz
import Theorems.hex_a2.hex_2a.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lams_cc
import Theorems.hex_34.hex_ab.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lams_cz
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_15.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sc
import Theorems.hex_c5.hex_4b.Thm_Formalism_FourierDecayAlt_P_Mx5_sc_mul
import Theorems.hex_28.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx6_G_cc
import Theorems.hex_96.hex_82.Thm_Formalism_FourierDecayAlt_P_Mx6_G_cz
import Theorems.hex_d1.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_G_sc
import Theorems.hex_25.hex_7c.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_Lam4
import Theorems.hex_5d.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx6_Lam_cc
import Theorems.hex_d1.hex_9e.Thm_Formalism_FourierDecayAlt_P_Mx6_Lam_cz
import Theorems.hex_a1.hex_a0.Thm_Formalism_FourierDecayAlt_P_Mx6_Lam_sc
import Theorems.hex_5a.hex_70.Thm_Formalism_FourierDecayAlt_P_Mx6_Lams_cc
import Theorems.hex_84.hex_ea.Thm_Formalism_FourierDecayAlt_P_Mx6_Lams_cz
import Theorems.hex_cb.hex_7d.Thm_Formalism_FourierDecayAlt_P_Mx6_Lams_sc
import Theorems.hex_7b.hex_76.Thm_Formalism_FourierDecayAlt_P_Mx6_N_G
import Theorems.hex_58.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_N_Lams
import Theorems.hex_77.hex_2f.Thm_Formalism_FourierDecayAlt_P_Mx6_N_cz
import Theorems.hex_f8.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_G
import Theorems.hex_05.hex_78.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_Lam
import Theorems.hex_02.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_cc
import Theorems.hex_3e.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_scalar_partial_fraction_identity
import Theorems.hex_fe.hex_d1.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_identity_four
import Theorems.hex_85.hex_ff.Thm_Formalism_FourierDecayAlt_P_Mx6_cz_cc
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_1e.hex_64.Thm_Formalism_FourierDecayAlt_P_Mx6_mt_eq
import Theorems.hex_eb.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx6_sc_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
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
theorem _root_.solution (hN : SSNorm) (hM : SSMixed) (hS : NabSS) (hK : Curvature) (hP : P.OK)
    (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (mt P D u * lA P D v - lA P D v * mt P D u) = kap P D (hh P v - hh P u) * (ggiA P D * ggiA P D) := by
  have hcurv : nabsA P D * nabA P D = nabA P D * nabsA P D +
      (kap P D fun π => ((2 * aC P π * P.TT : ℝ) : ℂ)) * (ggiA P D * ggiA P D) := by
    rw [← mul_assoc, ← hK P D]; abel
  have h := commutator_identity_four (nabA P D) (nabsA P D) (cc P D) (cz P D) (ggiA P D) (kap P D fun π => ((2 * aC P π * P.TT : ℝ) : ℂ))
    (Lams P D u) (abelian₂ P D v) (u + 1 / 2) (v + 1 / 2) (P.TT : ℂ) hcurv (Ns_cc P D) (N_cz P D) (N_G P D) (Ns_G P D)
    (Ns_Lam P D hS v) (N_Lams P D hS u) (G_cc P D) (G_cz P D) (cz_cc P D) (Lam_cc P D v) (Lam_cz P D v) (Lam_sc P D _ _)
    (Lams_cc P D u) (Lams_cz P D u) (Lams_sc P D _ _)
  rw [mt_eq, lA_eq, lowering_constant_eq_shift, h, L4.Lam4 P D hP u v hN hM]
  have e1 : ∀ f : Ty P → ℂ, ggiA P D * (ggiA P D * kap P D f) = kap P D f * (ggiA P D * ggiA P D) := fun f => by
    rw [← mul_assoc, G_sc, sc_mul, kap_sc]
  have e2 : ∀ z : ℂ, z • (ggiA P D * ggiA P D) = kap P D (fun _ => z) * (ggiA P D * ggiA P D) := fun z => by
    have : kap P D (fun _ => z) = algebraMap ℂ (A P D) z := (kap P D).commutes z
    rw [this, Algebra.smul_def]
  rw [e1, e2, ← add_mul, ← add_mul, ← map_add, ← map_add, ← smul_mul_assoc, ← map_smul]
  congr 2
  funext π
  have hs := WB.scalar_partial_fraction_identity P hP π u v hu hv
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh]
  rw [← hs]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
