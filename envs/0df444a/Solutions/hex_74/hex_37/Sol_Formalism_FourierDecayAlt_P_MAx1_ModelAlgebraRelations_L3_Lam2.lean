-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3.Lam2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:36.939722+00:00
-- url     : https://prove2.me/submissions/6d91c7a7-426a-44b5-afc5-9095ae504d7c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_54.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xEx_up
import Theorems.hex_3b.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xC_split
import Theorems.hex_14.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_rho_up
import Theorems.hex_0c.hex_4c.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_xC_split
import Theorems.hex_a3.hex_55.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_xEx_up
import Theorems.hex_88.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good0
import Theorems.hex_c5.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good1
import Theorems.hex_36.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_good0
import Theorems.hex_28.hex_c4.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_good1
import Theorems.hex_42.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_comm_sum
import Theorems.hex_78.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx5_xC_split
import Theorems.hex_d6.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx5_xEx_up
import Theorems.hex_17.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_comm_sum
import Theorems.hex_38.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_good0
import Theorems.hex_85.hex_5d.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_good1
import Theorems.hex_45.hex_e3.Thm_Formalism_FourierDecayAlt_P_Mx6_good0
import Theorems.hex_05.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_good1
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_93.hex_5c.Thm_Formalism_FourierDecayAlt_P_Mx6_xC_split
import Theorems.hex_f4.hex_7c.Thm_Formalism_FourierDecayAlt_P_Mx6_xEx_up
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up
import Theorems.hex_c9.hex_7b.Thm_Formalism_FourierDecayAlt_P_Mx7_xEx_up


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
theorem _root_.solution (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • ((kap P D fun π => (xC P π (u + 1))⁻¹) * abelian₂ P D v -
      abelian₂ P D v * (kap P D fun π => (xC P π (u + 1))⁻¹)) =
      (kap P D fun π => (xC P π (u + 1))⁻¹) * (abelian₂ P D u - abelian₂ P D v) := by
  have h := comm_sum P D (fun π => (xC P π (u + 1))⁻¹)
    (fun j π => (u + (rho P π j : ℂ) + 1) * (u + (rho P π j : ℂ))⁻¹ * (xC P π (u + 1))⁻¹) 1 u v
    (fun j hj π π' hU => by
      have h0 := good0 P hu π' hj
      have h1 := good1 P hu π' hj
      rw [xC_split P π' (u + 1) hj, xC_split P π (u + 1) hj,
        xEx_up P hU {j} (Finset.mem_singleton_self j), mul_inv, mul_inv]
      rw [rho_up P hU hj, if_pos rfl] at h0 h1 ⊢
      generalize (xEx P {j} π (u + 1))⁻¹ = Ei
      have h2 : u + 1 + ((rho P π j : ℂ) + 1) ≠ 0 := by intro h; apply h1; rw [← h]; ring
      have h3 : u + 1 + (rho P π j : ℂ) ≠ 0 := by intro h; apply h0; rw [← h]; ring
      field_simp
      ring)
    (fun j hj π => by
      have h1 := good0 P hu π hj
      have h2 := good0 P hv π hj
      simp only [rr]
      generalize (xC P π (u + 1))⁻¹ = Xi
      field_simp
      ring)
  rw [one_smul] at h
  exact h
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
