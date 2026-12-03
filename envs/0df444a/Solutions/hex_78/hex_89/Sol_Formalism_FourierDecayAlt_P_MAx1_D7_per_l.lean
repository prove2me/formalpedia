-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.per_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:35.135086+00:00
-- url     : https://prove2.me/submissions/b793c535-1487-4039-bfbd-96184301923b

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_14.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_rho_up
import Theorems.hex_90.hex_fb.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_kap
import Theorems.hex_3f.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_rho_up
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_fe.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_commutator_four_commuting
import Theorems.hex_8b.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_commutator_expansion_identity
import Theorems.hex_0b.hex_a2.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_shS
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_3a.hex_33.Thm_Formalism_FourierDecayAlt_P_Mx7_commutator_expansion_identity
import Theorems.hex_20.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx7_commutator_four_commuting
import Theorems.hex_c0.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_kap
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up
import Theorems.hex_60.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_shS
import Theorems.hex_b6.hex_19.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_kap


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
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (hSh : SSShift) (hR : RhoUp) (hNorm : SSNorm) (hMix : SSMixed) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (hP : P.OK) (u : ℂ)
    (l : ℕ) (hl : l ∈ Icc 1 (P.k - 1)) :
    ∑ j ∈ Icc 1 (P.k - 1), kap P D (bb P u l) * star (SS P D l) * (kap P D (bb P u j) * SS P D j) -
      ∑ j ∈ Icc 1 (P.k - 1), kap P D (bb P u j) * SS P D j * (kap P D (bb P u l) * star (SS P D l)) =
    kap P D fun π => (Nrm P l π : ℂ) * ((u + rho P π l)⁻¹ * (u + rho P π l + 1)⁻¹) -
      (NrmDown P l π : ℂ) * ((u + rho P π l)⁻¹ * (u + rho P π l - 1)⁻¹) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
  · have h1 : star (SS P D l) * kap P D (bb P u l) = (kap P D fun π => (u + rho P π l + 1)⁻¹) * star (SS P D l) :=
      shS hSh P D l _ _ (fun π π' hU => by
        show (u + (rho P π' l : ℂ))⁻¹ = (u + rho P π l + 1)⁻¹
        rw [rho_up hR P l hl π π' hU]; push_cast; rw [add_assoc])
    have h2 : SS P D l * kap P D (bb P u l) = (kap P D fun π => (u + rho P π l - 1)⁻¹) * SS P D l :=
      (hSh P D l _ _ (fun π π' hU => by
        show (u + (rho P π' l : ℂ) - 1)⁻¹ = (u + (rho P π l : ℂ))⁻¹
        rw [rho_up hR P l hl π π' hU]; push_cast; congr 1; ring)).symm
    rw [commutator_expansion_identity _ _ _ _ _ _ _ h1 h2 (hNorm P D hP l hl).1 (hNorm P D hP l hl).2, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← map_sub]
    refine congrArg (kap P D) (funext fun π => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, bb]
    ring
  · intro j hj hjl
    have h1 : star (SS P D l) * kap P D (bb P u j) = kap P D (bb P u j) * star (SS P D l) :=
      shS hSh P D l _ _ (fun π π' hU => by
        show (u + (rho P π' j : ℂ))⁻¹ = (u + (rho P π j : ℂ))⁻¹
        rw [hR P l π π' hU j hj, if_neg hjl, add_zero])
    have h2 : SS P D j * kap P D (bb P u l) = kap P D (bb P u l) * SS P D j :=
      (hSh P D j _ _ (fun π π' hU => by
        show (u + (rho P π' l : ℂ))⁻¹ = (u + (rho P π l : ℂ))⁻¹
        rw [hR P j π π' hU l hl, if_neg (Ne.symm hjl), add_zero])).symm
    exact commutator_four_commuting _ _ _ _ h1 h2 (kap_comm_kap P D _ _).eq (hMix P D hP l hl j hj hjl)
  · intro h; exact absurd hl h
end Formalism.FourierDecayAlt.P.MAx1.D7
