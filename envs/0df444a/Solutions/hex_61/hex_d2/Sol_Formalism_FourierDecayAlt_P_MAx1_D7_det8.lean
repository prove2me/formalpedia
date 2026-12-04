-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.det8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:49:02.46618+00:00
-- url     : https://prove2.me/submissions/715a22bf-00aa-4cc6-bc99-191f6c1b7758

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_d9.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_const
import Theorems.hex_4b.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_diagonal_entry
import Theorems.hex_41.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_t21
import Theorems.hex_98.hex_4c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_upper_right_entry
import Theorems.hex_8b.hex_d8.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_isPoly_upper_left_entry
import Theorems.hex_3d.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_const
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_c4.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_shift
import Theorems.hex_da.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_det_eight_at_good_point
import Theorems.hex_9a.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_q
import Theorems.hex_13.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_diagonal_entry
import Theorems.hex_ca.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_t21
import Theorems.hex_4e.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_upper_right_entry
import Theorems.hex_7c.hex_ab.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_isPoly_upper_left_entry
import Theorems.hex_d6.hex_36.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_good_of
import Theorems.hex_1c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_86.hex_3f.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_diagonal_entry
import Theorems.hex_39.hex_23.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_t21
import Theorems.hex_68.hex_40.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_upper_left_entry
import Theorems.hex_9b.hex_d6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_upper_right_entry
import Theorems.hex_36.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_const
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_fe.hex_b0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_shift
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_cd.hex_ba.Thm_Formalism_FourierDecayAlt_P_Mx7_det_eight_at_good_point
import Theorems.hex_a7.hex_a2.Thm_Formalism_FourierDecayAlt_P_Mx7_good_of
import Theorems.hex_fd.hex_57.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_diagonal_entry
import Theorems.hex_3e.hex_75.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_q
import Theorems.hex_0c.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_t21
import Theorems.hex_cf.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_upper_left_entry
import Theorems.hex_d8.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_isPoly_upper_right_entry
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
theorem _root_.solution (hSc : SSScalar) (hSh : SSShift) (hR : RhoUp) (hLF : LevFns) (hLN : LevNab) (hLNs : LevNabs)
    (hSG : StarGens) (hN : NabSS) (hNorm : SSNorm) (hMix : SSMixed) (hCurv : Curvature) (hQN : QQNormal)
    (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (hP : P.OK) (Y : ℂ) : Det8 P D Y := by
  have hg : ∀ Z, Z ∉ (↑(badSet P) : Set ℂ) → Det8 P D Z := by
    intro Z hZ
    have hZ' : Z ∉ badSet P := by simpa using hZ
    refine det_eight_at_good_point hSc hSh hR hLF hLN hLNs hSG hN hNorm hMix hCurv hQN P D hP Z ?_ ?_ ?_
    · intro π; have := good_of P Z hZ' 0 (Or.inl rfl) π; rwa [add_zero] at this
    · exact good_of P Z hZ' 1 (Or.inr (Or.inl rfl))
    · intro π; have := good_of P Z hZ' 2 (Or.inr (Or.inr rfl)) π
      rwa [show Z + 2 = Z + 1 + 1 by ring] at this
  have hfin : (↑(badSet P) : Set ℂ).Finite := Finset.finite_toSet _
  have p11 := isPoly_upper_left_entry P D
  have p12 := isPoly_upper_right_entry P D
  have p21 := isPoly_t21 P D
  have p22 := isPoly_diagonal_entry P D
  have s11 := p11.shift 1
  have s12 := p12.shift 1
  have s21 := p21.shift 1
  have s22 := p22.shift 1
  have pq := isPoly_q P D
  have p0 : IsPoly (fun _ : ℂ => (0 : A P D)) := IsPoly.const 0
  exact ⟨((s11.mul p21).sub (s21.mul p11)).ext p0 hfin (fun Z hZ => (hg Z hZ).1) Y,
    ((s11.mul p22).sub (s21.mul p12)).ext pq hfin (fun Z hZ => (hg Z hZ).2.1) Y,
    ((s12.mul p21).sub (s22.mul p11)).ext pq.neg hfin (fun Z hZ => (hg Z hZ).2.2.1) Y,
    ((s12.mul p22).sub (s22.mul p12)).ext p0 hfin (fun Z hZ => (hg Z hZ).2.2.2.1) Y,
    ((p11.mul s12).sub (p12.mul s11)).ext p0 hfin (fun Z hZ => (hg Z hZ).2.2.2.2.1) Y,
    ((p11.mul s22).sub (p12.mul s21)).ext pq hfin (fun Z hZ => (hg Z hZ).2.2.2.2.2.1) Y,
    ((p21.mul s12).sub (p22.mul s11)).ext pq.neg hfin (fun Z hZ => (hg Z hZ).2.2.2.2.2.2.1) Y,
    ((p21.mul s22).sub (p22.mul s21)).ext p0 hfin (fun Z hZ => (hg Z hZ).2.2.2.2.2.2.2) Y⟩
end Formalism.FourierDecayAlt.P.MAx1.D7
