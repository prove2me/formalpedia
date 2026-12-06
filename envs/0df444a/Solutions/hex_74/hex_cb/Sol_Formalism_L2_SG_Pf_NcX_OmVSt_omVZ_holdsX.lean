-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.OmVSt.omVZ_holdsX
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:15.49778+00:00
-- url     : https://prove2.me/submissions/69aebfc2-f2b2-4a0a-aec4-6e039cbc18df

import Mathlib
import Definitions.hex_a9.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVMemEFHolds
import Definitions.hex_8a.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVScaleHoldsX
import Definitions.hex_16.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFfX
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Definitions.hex_4c.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_LocalOmegaVolumeUnique
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OmegaUnramifiedHolds
import Definitions.hex_1a.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTHoldsX
import Theorems.hex_73.hex_3f.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVZ_omVBadT_holdsX
import Theorems.hex_45.hex_bb.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVc_omVScale_holdsX
import Theorems.hex_4c.hex_0f.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_omVPrim_holdsX
import Theorems.hex_30.hex_d4.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_omVSD_holdsX
import Theorems.hex_1a.hex_80.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omVZDet
import Theorems.hex_73.hex_0b.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omVZGram
import Theorems.hex_c4.hex_44.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omVZLocU
import Theorems.hex_50.hex_44.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omV_of
import Theorems.hex_7d.hex_93.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omega_lattice_holds
import Theorems.hex_ab.hex_5d.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omega_standard_holds
import Theorems.hex_e6.hex_1b.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omega_unramified_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.OmVSt
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
theorem solution : Formalism.L2.SG.Pf.NcVal.OmV X u' ψ := by
  exact omV_of X u' ψ (omega_standard_holds X ψ) (omega_lattice_holds X) (Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.omVSD_holdsX X)
    (omega_unramified_holds X) (Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.omVPrim_holdsX X u') (omVZGram X u') (omVZDet X u')
    (Formalism.L2.SG.Pf.NcVal.OmVSt.OmVc.omVScale_holdsX X u' ψ) (Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ.omVBadT_holdsX X u' ψ)
    (omVZLocU X ψ)
