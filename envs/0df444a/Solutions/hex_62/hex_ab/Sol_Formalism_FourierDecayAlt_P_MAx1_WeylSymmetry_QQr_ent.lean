-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.QQr_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:27:16.181255+00:00
-- url     : https://prove2.me/submissions/fe6d2479-f10f-423c-b87f-2d466b78d673

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_5b.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_star_mem_Cen
import Theorems.hex_fd.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_mem
import Theorems.hex_2a.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_SS_mem
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_85.hex_bd.Thm_Formalism_FourierDecayAlt_P_Mx8_SS_mem
import Theorems.hex_c0.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_mem
import Theorems.hex_ef.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx8_star_mem_Cen
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem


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
theorem _root_.solution (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (i : Fin P.r) (Y : ℂ) : Ent (Cen P D i) (QQr P D Y) := by
  have hz : zA P D ∈ Cen P D i := z_mem P D i _ (by simp)
  have hzb : zbA P D ∈ Cen P D i := z_mem P D i _ (by simp)
  have hgg : ggA P D ∈ Cen P D i := z_mem P D i _ (by simp)
  have hggi : ggiA P D ∈ Cen P D i := z_mem P D i _ (by simp)
  have hnab : nabA P D ∈ Cen P D i := z_mem P D i _ (by simp)
  have hnabs : nabsA P D ∈ Cen P D i := z_mem P D i _ (by simp)
  have hk := kap_mem P D i
  have hS := SS_mem P D i
  have hSs : ∀ l, star (SS P D l) ∈ Cen P D i := fun l => star_mem_Cen (hS l)
  have hl0 : l0A P D Y ∈ Cen P D i :=
    sub_mem (neg_mem hnab) (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem hzb hggi))
  have hm0 : m0A P D Y ∈ Cen P D i :=
    sub_mem (neg_mem hnabs) (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem hz hggi))
  have hx : xA P D Y ∈ Cen P D i := hk _
  have h21 : weightedSumBis P D Y ∈ Cen P D i := sum_mem fun l _ => mul_mem (hS l) (hk _)
  have h12 : S12 P D Y ∈ Cen P D i := sum_mem fun l _ => mul_mem (hk _) (hSs l)
  have h4 : S4 P D Y ∈ Cen P D i :=
    sum_mem fun l _ => sum_mem fun j _ => mul_mem (mul_mem (hSs l) (hS j)) (hk _)
  intro a b
  fin_cases a <;> fin_cases b
  · show t11 P D Y ∈ Cen P D i
    exact add_mem (add_mem (add_mem (add_mem (mul_mem hggi (hk _))
      (mul_mem (mul_mem (mul_mem hgg hx) hm0) hl0)) (mul_mem (mul_mem (mul_mem hgg hm0) hggi) h21))
      (mul_mem h12 hl0)) (mul_mem hggi h4)
  · show t12 P D Y ∈ Cen P D i
    exact add_mem (mul_mem (mul_mem hgg hx) hm0) h12
  · show t21 P D Y ∈ Cen P D i
    exact add_mem (mul_mem (mul_mem hgg hx) hl0) h21
  · show t22 P D Y ∈ Cen P D i
    exact mul_mem hgg hx
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
