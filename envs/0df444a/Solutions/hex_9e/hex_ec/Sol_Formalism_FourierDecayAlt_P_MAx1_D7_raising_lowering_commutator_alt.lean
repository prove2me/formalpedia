-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.raising_lowering_commutator_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:04.472063+00:00
-- url     : https://prove2.me/submissions/d390d980-54fd-41f2-8d80-2bb6ef293789

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_8c.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fn_comm
import Theorems.hex_82.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lA_eq
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_15.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_raising_constant_eq_shift
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_6b.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lowering_constant_eq_shift
import Theorems.hex_2a.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pf
import Theorems.hex_34.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absC
import Theorems.hex_9a.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_commutator_perturbed_product
import Theorems.hex_b3.hex_3c.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absFin
import Theorems.hex_80.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_fn_comm
import Theorems.hex_51.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lA_eq
import Theorems.hex_d3.hex_0b.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_mA_eq
import Theorems.hex_2d.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_raising_constant_eq_shift
import Theorems.hex_fe.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_sc_Ul
import Theorems.hex_9d.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_sc_Um
import Theorems.hex_40.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_ti_mul
import Theorems.hex_e9.hex_fa.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_commute_m0_Ul
import Theorems.hex_aa.hex_9a.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_commute_l0_Um
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_UmUl
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_3f.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_constant_eq_shift
import Theorems.hex_19.hex_47.Thm_Formalism_FourierDecayAlt_P_Mx7_UmUl
import Theorems.hex_6b.hex_7c.Thm_Formalism_FourierDecayAlt_P_Mx7_absC
import Theorems.hex_63.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx7_absFin
import Theorems.hex_c8.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx7_commutator_perturbed_product
import Theorems.hex_8c.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx7_commute_l0_Um
import Theorems.hex_78.hex_17.Thm_Formalism_FourierDecayAlt_P_Mx7_commute_m0_Ul
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_fb.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx7_lA_eq
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift
import Theorems.hex_a4.hex_a2.Thm_Formalism_FourierDecayAlt_P_Mx7_mA_eq
import Theorems.hex_33.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx7_pf
import Theorems.hex_e7.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx7_raising_constant_eq_shift
import Theorems.hex_d8.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx7_sc_Ul
import Theorems.hex_df.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx7_sc_Um
import Theorems.hex_0c.hex_45.Thm_Formalism_FourierDecayAlt_P_Mx7_ti_mul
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
theorem _root_.solution (hSc : SSScalar) (hSh : SSShift) (hR : RhoUp) (hLF : LevFns) (hLN : LevNab) (hLNs : LevNabs)
    (hSG : StarGens) (hN : NabSS) (hNorm : SSNorm) (hMix : SSMixed) (hCurv : Curvature)
    (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (hP : P.OK) (u : ℂ) (h0 : ∀ π, xC P π (u - 1) ≠ 0) (h1 : ∀ π, xC P π u ≠ 0)
    (h2 : ∀ π, xC P π (u + 1) ≠ 0) :
    mA P D u * lA P D u - lA P D u * mA P D u =
      qC P (u - 1) • (ti P D (u - 1) * ti P D u) - qC P u • (ti P D u * ti P D (u + 1)) := by
  obtain ⟨_, _, _, _, _, _, hGGi, _, hGdef⟩ := hLF P D
  obtain ⟨nz, _, _, _, _, nGi, _⟩ := hLN P D
  obtain ⟨nszb, _, _, _, _, nsGi, _⟩ := hLNs P D
  have czzb : Commute (zA P D) (zbA P D) := fn_comm P D _ _ _ _
  have cGiz : Commute (ggiA P D) (zA P D) := fn_comm P D _ _ _ _
  have cGizb : Commute (ggiA P D) (zbA P D) := fn_comm P D _ _ _ _
  have cK : Commute (kap P D fun π => ((2 * aC P π * P.TT : ℝ) : ℂ)) (ggiA P D) := kap_comm_sc P D _ _
  have cm : Commute (ggiA P D) (Um P D u) := sc_Um hSc P D _ _
  have cl : Commute (ggiA P D) (Ul P D u) := sc_Ul hSc P D _ _
  rw [mA_eq, lA_eq, commutator_perturbed_product _ _ _ _ _ (commute_m0_Ul hSc hN hLNs P D u) (commute_l0_Um hSc hN hSG hLN P D u) cm cl,
    UmUl hSh hR hNorm hMix P D hP u, raising_constant_eq_shift, lowering_constant_eq_shift,
    absC _ _ _ _ _ _ _ _ hGGi hGdef czzb.eq cGiz.eq cGizb.eq nz nGi nszb nsGi (hCurv P D), ti_mul, ti_mul,
    absFin _ _ _ _ cK, ← mul_smul_comm, ← mul_smul_comm, ← mul_sub]
  refine congrArg (fun t => ggiA P D * ggiA P D * t) ?_
  rw [← map_smul, ← map_smul, ← map_sub, ← map_one (kap P D), ← map_smul, ← map_add, ← map_add]
  refine congrArg (kap P D) (funext fun π => ?_)
  have := pf P hP π u (h0 π) (h1 π) (h2 π)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  rw [this]; push_cast; ring
end Formalism.FourierDecayAlt.P.MAx1.D7
