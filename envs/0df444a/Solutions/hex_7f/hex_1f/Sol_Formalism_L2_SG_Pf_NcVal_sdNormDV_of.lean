-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.sdNormDV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:22:26.065714+00:00
-- url     : https://prove2.me/submissions/9b3628be-52f3-4ebf-bfed-b316f6950fbf

import Mathlib
import Definitions.hex_6b.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdA
import Definitions.hex_f0.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdSd
import Definitions.hex_ec.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdTr
import Definitions.hex_06.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrd
import Theorems.hex_eb.hex_9c.Thm_Formalism_L2_SG_Pf_NcVal_SdW_sdFromAnn_holds
import Theorems.hex_fd.hex_b0.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_dV_ne_zero
import Theorems.hex_aa.hex_1c.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_dV_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution {D : D7} (X : HidaSetting D) (ψ : AddChar (AF X.B.I.F) ℂ) (hA : AnnX X ψ)
    (hψ : IsCharAF X.B.I.F ψ) (hs : IsStdChar ψ) : SdNormDV X ψ := by
  have c1 : SdFromAnn := SdW.sdFromAnn_holds
  intro v hv ι _
  refine c1 ψ v (dV v) hψ ?_ ?_ (hA hψ hs v) ι
  · exact X.B.I.cm.deg2
  · exact VolOrdW.dV_ne_zero (v := v)
end Formalism.L2.SG.Pf.NcVal
