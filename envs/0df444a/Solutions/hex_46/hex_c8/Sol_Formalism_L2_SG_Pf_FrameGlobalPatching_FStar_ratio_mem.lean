-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.ratio_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:24:51.969562+00:00
-- url     : https://prove2.me/submissions/b4c2c368-b1ff-47e5-828e-417b6de55419

import Mathlib
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_04.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInB
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Theorems.hex_a4.hex_b6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_uFi_mul
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_21.hex_bb.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_step
import Theorems.hex_3d.hex_7b.Thm_Formalism_L2_SG_Pf_BBTie_bt_sq_one_mem
import Theorems.hex_ce.hex_bf.Thm_Formalism_L2_SG_Pf_locDiffC_holds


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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (c b : Fin (D.R.rS + 1)) (h : c ≤ b) : uFi Zd p c * uF Zd p b ∈ (Zd.M p).L.O := by
  obtain ⟨k, hk, hkb⟩ := bt_frFac_step Zd p (Formalism.L2.SG.Pf.locDiffC_holds D Zd) c b h
  have h1 := uFi_mul Zd p c
  have h2 := sgnP'_sq p c
  have e : uFi Zd p c * uF Zd p b = sgnP' D p b * k * sgnP' D p c := by
    unfold uF at h1 ⊢
    rw [hkb]
    linear_combination (sgnP' D p b * k * sgnP' D p c) * h1 -
      (sgnP' D p b * k * uFi Zd p c * frFac Zd.δ p c) * h2
  rw [e]
  exact Subring.mul_mem _ (Subring.mul_mem _ (bt_sq_one_mem Zd p (sgnP'_sq p b)) hk)
    (bt_sq_one_mem Zd p (sgnP'_sq p c))
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
