-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.kapSurj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:11:10.996824+00:00
-- url     : https://prove2.me/submissions/dd5db00f-32d3-4124-b1da-ce7a34a6c662

import Mathlib
import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CMeasSbox
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Theorems.hex_82.hex_97.Thm_Formalism_L2_SG_Pf_NcReal_JX_surjLoc
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_65.hex_bc.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ee
import Theorems.hex_75.hex_84.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ef
import Theorems.hex_77.hex_71.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ew
import Theorems.hex_a7.hex_35.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ez
import Theorems.hex_1a.hex_15.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ff
import Theorems.hex_3c.hex_eb.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_fw
import Theorems.hex_9c.hex_fd.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_fz
import Theorems.hex_6a.hex_9f.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ww
import Theorems.hex_73.hex_5b.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_zw
import Theorems.hex_5b.hex_37.Thm_Formalism_L2_SG_Pf_NcReal_JX_frame_real_z_z_eq_neg
import Theorems.hex_17.hex_38.Thm_Formalism_L2_SG_Pf_NcReal_JX_kapV_eq
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_Tw_pos
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_3e.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX__c__c_6013acf22ab3
import Theorems.hex_f3.hex_83.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_kap_eq__c_cbe03735595f
import Theorems.hex_6f.hex_c6.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_measurable__c_69cef09a5ab3
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution : KapSurj := by
  intro D X u
  have hloc := fun v : InfinitePlace X.B.I.F => surjLoc (nX X) (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v)
    (ProductExactness.zV X u v) (ProductExactness.Tw_pos u) (fX_ee X v) (fX_ff X v) (fX_ef X v) (fX_ww X u v) (fX_ew X u v)
    (fX_fw X u v) (fX_ez X u v) (fX_fz X u v) (frame_real_z_z_eq_neg X u v) (fX_zw X u v)
  choose σL hσm hσ using hloc
  refine ⟨fun t v => σL v (fun i => Φc t (v, i)), ?_, fun t => ⟨fun v => (hσ v _).1, ?_⟩⟩
  · exact measurable_pi_lambda _ fun v => (hσm v).comp
      (measurable_pi_lambda _ fun i => (measurable_pi_apply (v, i)).comp measurable_Φc)
  · have hk : Φc (blk X u (fun v => σL v (fun i => Φc t (v, i)))) = Φc t := by
      rw [← kap_eq_Φc]
      funext p
      have := (hσ p.1 (fun i => Φc t (p.1, i))).2
      have h2 := congrFun (kapV_eq X u p.1 (fun v => σL v (fun i => Φc t (v, i)))) p.2
      exact h2.trans (congrFun this p.2)
    have := congrArg Ψc hk
    rwa [Ψc_Φc, Ψc_Φc] at this
end Formalism.L2.SG.Pf.NcReal.JX
