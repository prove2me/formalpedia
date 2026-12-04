-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.lowerStart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:14:05.879498+00:00
-- url     : https://prove2.me/submissions/9891758c-bd2f-4b23-b7ba-f881bb7546f7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_cc.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_isStart_step
import Theorems.hex_57.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_isSiteA
import Theorems.hex_a0.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_chainM
import Theorems.hex_fc.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_lowerCommutes
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_be.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx8_chainM
import Theorems.hex_ba.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx8_isSiteA
import Theorems.hex_b2.hex_de.Thm_Formalism_FourierDecayAlt_P_Mx8_isStart_step
import Theorems.hex_b9.hex_a1.Thm_Formalism_FourierDecayAlt_P_Mx8_lowerCommutes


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
namespace Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
theorem _root_.solution (h : StartIsStart) : LowerStart := by
  intro P D _ hP l
  have key : ∀ d i : ℕ, i + d = P.r → IsStart (QQlev P D l i) (qC P) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have e : QQlev P D l i = (startM P D l).QQ := by
        funext Y
        rw [show i = P.r by omega]
        exact (chainM P D l).1 Y
      rw [e]
      exact h P D hP l
    | succ d ih =>
      intro i hi
      have hlt : i < P.r := by omega
      have e : QQlev P D l i = fun Y => (Ts (siteA P D ⟨i, hlt⟩) (star Y))ᴴ * QQlev P D l (i + 1) Y *
          Ts (siteA P D ⟨i, hlt⟩) Y := by
        funext Y
        exact (chainM P D l).2 ⟨i, hlt⟩ Y
      rw [e]
      exact isStart_step _ _ _ (isSiteA P D _) (lowerCommutes P D l ⟨i, hlt⟩) (ih (i + 1) (by omega))
  intro i hi
  exact key (P.r - i) i (by omega)
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
