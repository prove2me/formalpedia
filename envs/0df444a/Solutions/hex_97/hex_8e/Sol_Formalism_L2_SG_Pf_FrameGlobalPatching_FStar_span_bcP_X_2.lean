-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.span_bcP_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:17.314115+00:00
-- url     : https://prove2.me/submissions/1fa8894d-f377-4fdc-9667-9b5fc41a6c1c

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Theorems.hex_81.hex_fb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__eq_b16dfa8f538c
import Theorems.hex_c0.hex_aa.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_frame_cs
import Theorems.hex_b6.hex_ae.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_exists_baseChange_flagVector_eq_smul
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_07.hex_47.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_clear
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5a.hex_be.Thm_Formalism_L2_SG_Pf_PCountEx_clear
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_25.hex_45.Thm_P2M_Formalism_L2_SG_Pf_LocalDenominators_baseChange_smul__61787e781e93
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism.L2.SG.Pf.AtPt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') :
    Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (Xsp F' : Set (VS D).V)) =
      Submodule.span (D.s.atP p).Ep (Set.range fun a : Fin D.R.rS => locF' Zd p F' a.castSucc) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span D.host.E (Set.range F'.fl.e) := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨w, hw⟩ := exists_baseChange_flagVector_eq_smul Zd p F' a
      rw [SetLike.mem_coe, hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | zero => rw [SetLike.mem_coe, map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [SetLike.mem_coe, map_add]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [SetLike.mem_coe, Formalism.L2.SG.Pf.LocalDenominators.baseChange_smul₂]
      exact Submodule.smul_mem _ _ hy
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    show locF' Zd p F' a.castSucc ∈ _
    rw [locF'_eq, frame_cs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F'.fl.e a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
