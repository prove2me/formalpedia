-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L4.Lam4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:38.731536+00:00
-- url     : https://prove2.me/submissions/f15cd3c5-23f6-4d9b-8612-b9661a2528cf

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_mul
import Theorems.hex_26.hex_cd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_mul
import Theorems.hex_1b.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_comm
import Theorems.hex_ba.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_S_shift
import Theorems.hex_5e.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ss_shift
import Theorems.hex_71.hex_35.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_kap_sum__10065525a78d
import Theorems.hex_1a.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_rr_up_same
import Theorems.hex_4c.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_rr_up_ne
import Theorems.hex_2e.hex_7f.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_rho_unchanged_off_index
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_43.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_mul
import Theorems.hex_40.hex_cc.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_rho_unchanged_off_index
import Theorems.hex_40.hex_92.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_rr_up_ne
import Theorems.hex_d3.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_rr_up_same
import Theorems.hex_b4.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_S_shift
import Theorems.hex_89.hex_91.Thm_Formalism_FourierDecayAlt_P_Mx6_Ss_shift
import Theorems.hex_58.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_comm
import Theorems.hex_fb.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_a1.hex_14.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_mul
import Theorems.hex_53.hex_5e.Thm_P2M_Formalism_FourierDecayAlt_P_Mx6_L4_kap_sum__1aec61f2ed62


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L4
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L4
theorem _root_.solution (hP : P.OK) (u v : ℂ) (hN : SSNorm) (hM : SSMixed) :
    Lams P D u * abelian₂ P D v - abelian₂ P D v * Lams P D u = kap P D fun π => ∑ j ∈ Icc 1 (P.k - 1),
      (((Nrm P j π : ℝ) : ℂ) / ((u + (rho P π j : ℂ) + 1) * (v + (rho P π j : ℂ) + 1)) -
        ((NrmDown P j π : ℝ) : ℂ) / ((u + (rho P π j : ℂ)) * (v + (rho P π j : ℂ)))) := by
  rw [kap_sum' P D _ (fun j π => ((Nrm P j π : ℝ) : ℂ) / ((u + (rho P π j : ℂ) + 1) * (v + (rho P π j : ℂ) + 1)) -
        ((NrmDown P j π : ℝ) : ℂ) / ((u + (rho P π j : ℂ)) * (v + (rho P π j : ℂ))))]
  have e1 : Lams P D u * abelian₂ P D v =
      ∑ i ∈ Icc 1 (P.k - 1), ∑ j ∈ Icc 1 (P.k - 1), lams P D i u * lam P D j v := Finset.sum_mul_sum _ _ _ _
  have e2 : abelian₂ P D v * Lams P D u =
      ∑ i ∈ Icc 1 (P.k - 1), ∑ j ∈ Icc 1 (P.k - 1), lam P D j v * lams P D i u := by
    unfold Lams abelian₂
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_sub_distrib]
  have hlam : ∀ j ∈ Icc 1 (P.k - 1), lam P D j v = SS P D j * kap P D (rr1 P j v) := fun j hj =>
    S_shift P D j _ _ fun π π' h => rr_up_same P hj h v
  rw [Finset.sum_eq_single_of_mem i hi]
  ·
    have h1 : lams P D i u * lam P D i v = kap P D ((fun π => ((Nrm P i π : ℝ) : ℂ)) * (rr1 P i u * rr1 P i v)) := by
      unfold lams lam
      rw [mul_assoc, ← mul_assoc (kap P D _) (kap P D _), kap_mul,
        S_shift P D i (rr1 P i u * rr1 P i v) _ (fun π π' h => by
          show rr P i u π' * rr P i v π' = rr1 P i u π * rr1 P i v π
          rw [rr_up_same P hi h, rr_up_same P hi h]),
        ← mul_assoc, (hN P D hP i hi).1, kap_mul]
    have h2 : lam P D i v * lams P D i u = kap P D (rr P i v * (fun π => ((NrmDown P i π : ℝ) : ℂ)) * rr P i u) := by
      unfold lams lam
      rw [mul_assoc, ← mul_assoc (SS P D i), (hN P D hP i hi).2, kap_mul, kap_mul, mul_assoc]
    rw [h1, h2, ← map_sub]
    congr 1
    funext π
    simp only [Pi.sub_apply, Pi.mul_apply, rr, rr1]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  · intro j hj hne
    rw [sub_eq_zero, hlam j hj]
    unfold lams
    have h3 : kap P D (rr P i u) * SS P D j = SS P D j * kap P D (rr P i u) :=
      S_shift P D j _ _ fun π π' h => rr_up_ne P hi (Ne.symm hne) h u
    have h4 : kap P D (rr1 P j v) * star (SS P D i) = star (SS P D i) * kap P D (rr1 P j v) :=
      (Ss_shift P D i _ _ fun π π' h => rho_unchanged_off_index P hj hne h v).symm
    calc star (SS P D i) * kap P D (rr P i u) * (SS P D j * kap P D (rr1 P j v))
        = star (SS P D i) * (kap P D (rr P i u) * SS P D j) * kap P D (rr1 P j v) := by simp only [mul_assoc]
      _ = star (SS P D i) * SS P D j * (kap P D (rr P i u) * kap P D (rr1 P j v)) := by rw [h3]; simp only [mul_assoc]
      _ = SS P D j * star (SS P D i) * (kap P D (rr1 P j v) * kap P D (rr P i u)) := by
          rw [hM P D hP i hi j hj hne, kap_comm]
      _ = SS P D j * (star (SS P D i) * kap P D (rr1 P j v)) * kap P D (rr P i u) := by simp only [mul_assoc]
      _ = SS P D j * kap P D (rr1 P j v) * (star (SS P D i) * kap P D (rr P i u)) := by rw [← h4]; simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L4
