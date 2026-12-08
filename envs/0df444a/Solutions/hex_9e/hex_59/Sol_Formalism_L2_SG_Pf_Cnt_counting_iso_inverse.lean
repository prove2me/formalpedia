-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.counting_iso_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:22.407774+00:00
-- url     : https://prove2.me/submissions/3553338c-0c1a-4ad3-8770-4cf98ee86872

import Mathlib
import Definitions.hex_4a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OrbitFinR
import Definitions.hex_58.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CntIso
import Theorems.hex_10.hex_e2.Thm_Formalism_L2_SG_Pf_Cnt_ci_EZ_map
import Theorems.hex_3b.hex_e5.Thm_Formalism_L2_SG_Pf_Cnt_ci_rel_map
import Theorems.hex_37.hex_c6.Thm_Formalism_L2_SG_Pf_Cnt_ci_mapF_symm
import Theorems.hex_f7.hex_4f.Thm_Formalism_FourierDecayAlt_P_A6x8_iso_symm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_bb.hex_a7.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_G0_mapFlag
import Theorems.hex_71.hex_f8.Thm_Formalism_L2_SG_RealObj_FlagExtensionRegularity_flag_ext
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3f.hex_40.Thm_P2M_PI_RepsIndep_Tr_mapL_symm__81866ebe9148
import Theorems.hex_79.hex_1d.Thm_PI_RepsIndep_Tr_cntCl_equiv
import Theorems.hex_08.hex_c0.Thm_PI_RepsIndep_Tr_flag_ext
import Theorems.hex_c3.hex_db.Thm_PI_RepsIndep_Tr_gmap_symm_gmap
import Theorems.hex_ce.hex_f2.Thm_PI_RepsIndep_Tr_mapL_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PI.RepsIndep.Tr
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : CntIsoInv := by
  intro D β hβ T T' F0 Λ Z
  have hβ' := iso_symm hβ
  have hΛ : Formalism.HermitianLatticesTheory.gmap β.symm (Formalism.HermitianLatticesTheory.gmap β Λ) = Λ := gmap_symm_gmap β Λ
  have hF : Formalism.L2.SG.Saturated.mapFlag β hβ F0 = mapF β hβ F0 := flag_ext rfl rfl
  rw [hF]
  show Formalism.MainNotions.S.Cnt.cntCl (EZ T' (mapF β hβ F0) (Formalism.HermitianLatticesTheory.gmap β Λ) Z) (NilradicalFlagMoved (mapF β hβ F0) (Formalism.HermitianLatticesTheory.gmap β Λ)) =
    Formalism.MainNotions.S.Cnt.cntCl (EZ T' F0 Λ Z) (NilradicalFlagMoved F0 Λ)
  refine cntCl_equiv (mapL β hβ) (mapL β.symm hβ') (mapL_symm hβ) (mapL_symm' hβ hβ') _ _ _ _
    (fun F' => ⟨fun h => ?_, fun h => ci_EZ_map hβ h⟩) (fun F' F'' => ⟨fun h => ?_, fun h => ci_rel_map hβ h⟩)
  · have e := ci_EZ_map hβ' h
    rw [mapL_symm hβ, ci_mapF_symm hβ, hΛ] at e
    exact e
  · have e := ci_rel_map hβ' h
    rw [mapL_symm hβ, mapL_symm hβ, ci_mapF_symm hβ, hΛ] at e
    exact e
end Formalism.L2.SG.Pf.Cnt
