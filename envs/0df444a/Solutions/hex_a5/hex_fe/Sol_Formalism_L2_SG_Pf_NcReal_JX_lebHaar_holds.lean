-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.lebHaar_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:50.360801+00:00
-- url     : https://prove2.me/submissions/0b3b69af-2435-4c6d-b299-64ba88f33bba

import Mathlib
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Definitions.hex_ae.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NChartP
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Definitions.hex_d5.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXHU
import Definitions.hex_a5.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXLeb
import Theorems.hex_95.hex_6a.Thm_Formalism_L2_SG_Pf_NcReal_JX_lebLoc
import Theorems.hex_ff.hex_0a.Thm_Formalism_L2_SG_Pf_NcReal_JX_map_uncurry_volume
import Theorems.hex_17.hex_38.Thm_Formalism_L2_SG_Pf_NcReal_JX_kapV_eq
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_c9.hex_e4.Thm_Formalism_L2_SG_Pf_LsNc5_kap_measurable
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
import Theorems.hex_d8.hex_57.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_NinfG_coe
import Theorems.hex_f9.hex_ca.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_pi_conc
import Theorems.hex_1b.hex_31.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_pi_map_mul_left
import Theorems.hex_d8.hex_62.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_pi_ne_zero
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_Tw_pos
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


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
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution : LsNc5.LebHaar := by
  intro D X u
  have hloc := fun v : InfinitePlace X.B.I.F => lebLoc (nX X) (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v)
    (ProductExactness.zV X u v) (ProductExactness.Tw_pos u) (fX_ee X v) (fX_ff X v) (fX_ef X v) (fX_ww X u v) (fX_ew X u v)
    (fX_fw X u v) (fX_ez X u v) (fX_fz X u v) (frame_real_z_z_eq_neg X u v) (fX_zw X u v)
  choose lam hH hM hmap using hloc
  haveI : ∀ v, SigmaFinite (lam v) := fun v => (hH v).1
  have hco : X.NinfU u = (ProductExactness.NinfG X u : Set X.B.I.Ginf) := (ProductExactness.NinfG_coe X u).symm
  refine ⟨Measure.pi lam, ⟨inferInstance, ProductExactness.PiM.pi_ne_zero _ fun v => (hH v).2.1, ?_, ?_⟩, ?_⟩
  · rw [hco, ProductExactness.NinfG, Subgroup.coe_pi]
    exact ProductExactness.PiM.pi_conc _ _ fun v => (hH v).2.2.1
  · intro g hg
    rw [hco] at hg
    exact ProductExactness.PiM.pi_map_mul_left _ g fun v => (hH v).2.2.2 (g v) (hg v (Set.mem_univ v))
  · have hK' : (fun (s : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) =>
        kapL (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v) (ProductExactness.zV X u v) (s v)) =
        (MeasurableEquiv.curry (InfinitePlace X.B.I.F) (LsNc5.CIdx D.R.rS D.R.k) ℝ) ∘ LsNc5.kap X u := by
      funext s v i
      exact (congrFun (kapV_eq X u v s) i).symm
    have hK'm : Measurable (fun (s : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) =>
        kapL (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v) (ProductExactness.zV X u v) (s v)) := by
      rw [hK']
      exact (MeasurableEquiv.curry _ _ ℝ).measurable.comp (LsNc5.kap_measurable X u)
    have hkap : LsNc5.kap X u = (fun F : InfinitePlace X.B.I.F → LsNc5.CIdx D.R.rS D.R.k → ℝ =>
        fun p : InfinitePlace X.B.I.F × LsNc5.CIdx D.R.rS D.R.k => F p.1 p.2) ∘ (fun (s : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) =>
          kapL (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v) (ProductExactness.zV X u v) (s v)) := by
      funext s p
      exact congrFun (kapV_eq X u p.1 s) p.2
    have hunc : Measurable (fun F : InfinitePlace X.B.I.F → LsNc5.CIdx D.R.rS D.R.k → ℝ =>
        fun p : InfinitePlace X.B.I.F × LsNc5.CIdx D.R.rS D.R.k => F p.1 p.2) :=
      measurable_pi_lambda _ fun p : InfinitePlace X.B.I.F × LsNc5.CIdx D.R.rS D.R.k =>
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    haveI : ∀ v, SigmaFinite ((lam v).map
        (kapL (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v) (ProductExactness.zV X u v))) := fun v => by
      rw [hmap v]; infer_instance
    rw [hkap, ← Measure.map_map hunc hK'm, Measure.pi_map_pi (fun v => hM v)]
    simp_rw [hmap]
    exact map_uncurry_volume
end Formalism.L2.SG.Pf.NcReal.JX
