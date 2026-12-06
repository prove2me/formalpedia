-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Cm_inv_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:44.739239+00:00
-- url     : https://prove2.me/submissions/34af2b4e-7166-424d-81d4-e74cd49e4507

import Mathlib
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_04.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInB
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Theorems.hex_70.hex_56.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Cm_mul
import Theorems.hex_3e.hex_33.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Cm_one
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_81.hex_74.Thm_Formalism_L2_SG_Pf_BBTie_bt_unitri_det
import Theorems.hex_24.hex_28.Thm_Formalism_L2_SG_Pf_PCount_isUp_inv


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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.BBTie Formalism.L2.SG.Pf.GeneratorChange
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (p : PlF D) (ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E))
    (h0 : ∀ a b, b < a → ξ a b = 0) (h1 : ∀ a, ξ a a = 1) :
    Cm Zd p ξ⁻¹ * Cm Zd p ξ = 1 ∧ Cm Zd p ξ * Cm Zd p ξ⁻¹ = 1 ∧
      (∀ a b, b < a → ξ⁻¹ a b = 0) ∧ (∀ a, ξ⁻¹ a a = 1) := by
  have hdet : IsUnit ξ.det := bt_unitri_det ξ h0 h1
  have hup : IsUp ξ⁻¹ := isUp_inv ⟨h1, fun a b hab => h0 b a hab⟩
  refine ⟨?_, ?_, fun a b hab => hup.2 b a hab, hup.1⟩
  · rw [Cm_mul, Matrix.nonsing_inv_mul ξ hdet, Cm_one]
  · rw [Cm_mul, Matrix.mul_nonsing_inv ξ hdet, Cm_one]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
