-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.starGens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:16:12.023681+00:00
-- url     : https://prove2.me/submissions/dc394fb7-d8f2-473c-a295-f370303f171d

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_9a.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_star_sc
import Theorems.hex_45.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx1_star_sc
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
theorem _root_.solution : StarGens := by
  intro P D _
  refine ⟨fun l => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact star_sc P D _
  · exact star_sc P D _
  · rw [pA, star_sc, pbA, sc, sc, ← map_neg]
    congr 1
    refine Prod.ext ?_ ?_
    · rfl
    · show MulOpposite.op (D.ev (M.vc l)) = -MulOpposite.op (-D.ev (M.vc l))
      simp
  · exact star_sc P D _
  · exact star_sc P D _
  · exact star_sc P D _
  · exact star_sc P D _
  · simp only [nabA, nabsA, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext π
    simp only [Pi.star_apply, star_add, star_smul, star_mul]
    have h1 : star D.dzP = -D.dzbP := by
      refine Prod.ext ?_ ?_
      · rfl
      · show MulOpposite.op (D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz) =
          -MulOpposite.op (-(D.mulOp (D.inv (D.x M.vz)) * D.ev M.vz))
        rw [MulOpposite.op_neg, neg_neg]
    have h2 : star (D.ggiP P.TT) * star D.zbP = D.zP * D.ggiP P.TT := by
      refine Prod.ext ?_ ?_
      · show D.mulOp _ * D.mulOp _ = D.mulOp _ * D.mulOp _
        ext h : 1; simp [DAlg.mulOp, mul_left_comm]
      · show MulOpposite.op (D.mulOp _ * D.mulOp _) = MulOpposite.op (D.mulOp _ * D.mulOp _)
        congr 1
        ext h : 1; simp [DAlg.mulOp, mul_left_comm]
    rw [h1, h2]; simp
end Formalism.FourierDecayAlt.P.MAx1
