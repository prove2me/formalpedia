-- Prove2me | solution 2 for P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ylift__dec_4969555de922
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:48.398931+00:00
-- url     : https://prove2.me/submissions/dc116ec9-f60a-4347-a5ea-ea3e8fb3ba65

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_d3.hex_38.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_dec
import Theorems.hex_56.hex_32.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_span_swap
import Theorems.hex_c8.hex_84.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_fvec_mem_Xplus
import Theorems.hex_d9.hex_94.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_UUE_le_span
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_9f.hex_b6.Thm_Formalism_L2_SG_Pf_mem_orth_iff_sat
import Theorems.hex_a6.hex_75.Thm_Formalism_MainNotions_LocalOrbitGerms_dec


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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open BwdCut BwdBetaCut BwdBetaS OmP Formalism.L2.SG.Pf.ScalarFramePf Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
theorem _root_.solution (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hdet : (Zhat F'.fl F.fl).det ≠ 0)
    {Ω : (VS D).V} (hΩ : OmV F'.fl F.fl Ω) {y : (VS D).V} (hy : y ∈ Ylift' Λ F F') :
    ∃ x ∈ F'.fl.X, ∃ c : D.host.E, y = x + c • (F'.fl.z + T' • Ω) := by
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
  have hs := UUE_le_span Λ F F' hz hz' hy1
  rw [span_swap] at hs
  refine dec F'.fl F.fl hdet hΩ hs fun a => ?_
  rw [Formalism.L2.SG.Pf.mem_orth_iff_sat 1 (Subgroup.one_mem _)] at hy2
  exact hy2 _ (fvec_mem_Xplus F'.fl a)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
