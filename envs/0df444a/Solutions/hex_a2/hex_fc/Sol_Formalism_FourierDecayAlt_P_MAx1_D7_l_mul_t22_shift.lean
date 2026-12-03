-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.l_mul_t22_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:22:03.312843+00:00
-- url     : https://prove2.me/submissions/ad756ba9-590d-455f-884c-f936ae363387

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_8c.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fn_comm
import Theorems.hex_be.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kappa_commute_l0
import Theorems.hex_82.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lA_eq
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_6b.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lowering_constant_eq_shift
import Theorems.hex_e4.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lowering_intertwine_gamma
import Theorems.hex_25.hex_93.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absLG2
import Theorems.hex_80.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_fn_comm
import Theorems.hex_51.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lA_eq
import Theorems.hex_fe.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_sc_Ul
import Theorems.hex_da.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lower_shift_commute_coordinate
import Theorems.hex_5a.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kappa_commute_l0
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_45.hex_77.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_l0
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_fd.hex_ab.Thm_Formalism_FourierDecayAlt_P_Mx7_absLG2
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_4a.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_l0
import Theorems.hex_fb.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx7_lA_eq
import Theorems.hex_1a.hex_73.Thm_Formalism_FourierDecayAlt_P_Mx7_lower_shift_commute_coordinate
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift
import Theorems.hex_7c.hex_e1.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_intertwine_gamma
import Theorems.hex_d8.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx7_sc_Ul
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc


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
theorem _root_.solution (hSc : SSScalar) (hSh : SSShift) (hR : RhoUp) (hLF : LevFns) (hLN : LevNab) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ)
    (h0 : ∀ π, xC P π Y ≠ 0) (h1 : ∀ π, xC P π (Y + 1) ≠ 0) :
    lA P D Y * t22 P D (Y + 1) = t22 P D (Y + 1) * lA P D (Y + 1) := by
  obtain ⟨_, _, _, _, _, _, hGGi, hGiG, _⟩ := hLF P D
  obtain ⟨_, _, _, _, nG, _, _⟩ := hLN P D
  have cGzb : Commute (ggA P D) (zbA P D) := fn_comm P D _ _ _ _
  have cGGi : Commute (ggA P D) (ggiA P D) := fn_comm P D _ _ _ _
  have hGb : ggA P D * (zbA P D * ggiA P D) = zbA P D := by rw [← mul_assoc, cGzb.eq, mul_assoc, hGGi, mul_one]
  have hbG : (zbA P D * ggiA P D) * ggA P D = ggA P D * (zbA P D * ggiA P D) := (cGzb.mul_right cGGi).eq.symm
  have hLG : l0A P D Y * ggA P D = ggA P D * l0A P D (Y + 1) := by
    rw [lowering_constant_eq_shift, lowering_constant_eq_shift]
    exact absLG2 _ _ _ _ nG hbG hGb _ _ (by ring)
  rw [lA_eq, lA_eq, t22]
  exact lowering_intertwine_gamma _ _ _ _ _ _ _ hLG (kappa_commute_l0 P D _ _) (lower_shift_commute_coordinate hSh hR P D Y h0 h1) (sc_Ul hSc P D _ _)
    (kap_comm_sc P D _ _).symm cGGi
end Formalism.FourierDecayAlt.P.MAx1.D7
