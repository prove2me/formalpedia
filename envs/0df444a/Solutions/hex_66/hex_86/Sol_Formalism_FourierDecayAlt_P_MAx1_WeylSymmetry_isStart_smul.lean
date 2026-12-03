-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.isStart_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:47.47816+00:00
-- url     : https://prove2.me/submissions/c4fbdcfb-a1b7-417b-9230-feb922e9a31c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_b1.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kronecker_E1_smul
import Theorems.hex_bd.hex_e2.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_eval_two_smul
import Theorems.hex_0f.hex_fe.Thm_Formalism_FourierDecayAlt_P_Mx8_eval_two_smul
import Theorems.hex_bc.hex_45.Thm_Formalism_FourierDecayAlt_P_Mx8_kronecker_E1_smul
import Theorems.hex_f7.hex_7a.Thm_Formalism_FourierDecayAlt_P_Wd4_eval_two_smul
import Theorems.hex_55.hex_61.Thm_Formalism_FourierDecayAlt_P_Wd4_kronecker_E1_smul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
theorem _root_.solution (QQ : ℂ → M2 A) (q : ℂ → ℂ) (s : ℂ) (hs : s * s = 1) (hs' : star s = s)
    (h : IsStart QQ q) : IsStart (fun Y => s • QQ Y) q := by
  refine ⟨fun Y hY => ?_, fun Y Y' => ?_, fun Y => ⟨?_, ?_⟩, h.q_real⟩
  · show (s • QQ Y)ᴴ = s • QQ Y
    rw [Matrix.conjTranspose_smul, hs', h.herm Y hY]
  · simp only [kronecker_E1_smul, eval_two_smul, mul_smul_comm, smul_mul_assoc]
    rw [h.rtt Y Y']
  · simp only [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc, smul_smul, hs, one_smul]
    exact (h.det Y).1
  · simp only [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc, smul_smul, hs, one_smul]
    exact (h.det Y).2
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
