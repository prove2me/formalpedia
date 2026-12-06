-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ.omVBadT_holdsX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:39.207843+00:00
-- url     : https://prove2.me/submissions/82a476a7-d0f4-40f5-af7a-08578c179745

import Mathlib
import Definitions.hex_a9.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVMemEFHolds
import Definitions.hex_8a.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVScaleHoldsX
import Definitions.hex_16.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFfX
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Definitions.hex_4c.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_LocalOmegaVolumeUnique
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OmegaUnramifiedHolds
import Definitions.hex_1a.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTHoldsX
import Theorems.hex_f0.hex_48.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVGram_holds
import Theorems.hex_7d.hex_93.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omega_lattice_holds
import Theorems.hex_ab.hex_5d.Thm_Formalism_L2_SG_Pf_NcX_OmVSt_omega_standard_holds
import Theorems.hex_06.hex_d4.Thm_PI_OmVe_Top_fFInertB_holds
import Theorems.hex_dc.hex_5c.Thm_PI_OmVe_Top_fFSplitB_holds
import Theorems.hex_ca.hex_0f.Thm_PI_OmVe_fFInertB_holds
import Theorems.hex_9d.hex_84.Thm_PI_OmVe_fFSplitB_holds
import Theorems.hex_d5.hex_e6.Thm_PI_OmVg_omVBadT_of_ffX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
theorem _root_.solution : Formalism.L2.SG.Pf.NcX.OmVSt.OmVBadT X u' ψ :=
  PI.OmVg.omVBadT_of_ffX X u' ψ (Formalism.L2.SG.Pf.NcX.OmVSt.omega_standard_holds X ψ) (Formalism.L2.SG.Pf.NcX.OmVSt.omega_lattice_holds X)
    (OmW.omVGram_holds X u') PI.OmVe.Top.fFInertB_holds PI.OmVe.Top.fFSplitB_holds
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
