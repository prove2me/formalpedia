-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.wq_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:54:44.351069+00:00
-- url     : https://prove2.me/submissions/52998f19-74c8-4d37-85b9-cf7798a91211

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_9f.hex_06.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_coordinate_polynomial_monic
import Theorems.hex_4a.hex_c7.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_natDegree_x_polynomial
import Theorems.hex_70.hex_c7.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_wNum_deg
import Theorems.hex_91.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx5_coordinate_polynomial_monic
import Theorems.hex_ad.hex_bc.Thm_Formalism_FourierDecayAlt_P_Mx5_natDegree_x_polynomial
import Theorems.hex_cd.hex_fb.Thm_Formalism_FourierDecayAlt_P_Mx5_wNum_deg
import Theorems.hex_cb.hex_fd.Thm_Formalism_FourierDecayAlt_P_weight_exact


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
theorem _root_.solution (hP : P.OK) (π : Ty P) : (wNum P π /ₘ coordinatePolynomial P π).natDegree ≤ P.k + 1 ∧
    (wNum P π /ₘ coordinatePolynomial P π).coeff (P.k + 1) = -((P.T : ℂ) * P.T') := by
  have hk := hP.k_pos
  have hm := coordinate_polynomial_monic P π
  have hd := natDegree_x_polynomial P π
  obtain ⟨h1, h2⟩ := wNum_deg P hk π
  have h3 : (wNum P π /ₘ coordinatePolynomial P π).natDegree ≤ P.k + 1 := by
    rw [natDegree_divByMonic _ hm, hd]; omega
  refine ⟨h3, ?_⟩
  have h6 := coeff_mul_add_eq_of_natDegree_le hd.le h3
  rw [← weight_exact P hP π] at h6
  have h7 : (coordinatePolynomial P π).coeff (P.k - 1) = 1 := by
    have := hm.coeff_natDegree
    rwa [hd] at this
  have e : P.k - 1 + (P.k + 1) = 2 * P.k := by omega
  rw [h7, one_mul, e, h2] at h6
  exact h6.symm
end Formalism.FourierDecayAlt.P.MAx1.D5
